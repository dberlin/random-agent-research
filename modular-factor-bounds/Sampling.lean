import ModularCircuit
import PromiseDensity
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Sampling and false-positive bounds, including arbitrary prescribed positions. -/
namespace ModularFactorBounds
open Finset Real
open scoped Classical
noncomputable section

variable {n k w l p S d : ℕ} {θ ρ δ : ℝ}

abbrev Word (l : ℕ) := Fin l → Bool
abbrev Positions (l k : ℕ) := Fin l ↪ Fin k

def target (z : Positions l k) (r : ℕ) : Word l := fun i => r.testBit (z i)
def miss (a b : Bool) : ℝ := if a = b then 0 else 1
def errors (a b : Word l) := ∑ i, miss (a i) (b i)

def hits (n : ℕ) (z : Positions l k) (θ : ℝ) (f : Fin l → Signal) :=
  (promise n k).filter fun N => errors (fun i => f i N) (target z N.minFac) ≤ θ*l

/-- Uniform success over distinct promised integers; either of two output
words may witness success. For a single word duplicate the output taps. -/
def Recovers (n : ℕ) (z : Positions l k) (ρ δ : ℝ) (out : Bool × Fin l → Signal) : Prop :=
  δ * (promise n k).card ≤ ((promise n k).filter fun N => ∃ b : Bool,
    errors (fun i => out (b,i) N) (target z N.minFac) ≤ ρ*l).card

def entropyGap (θ : ℝ) := Real.log 2 - Real.binEntropy θ

private theorem error_ball (hθ : 0 < θ) (hθ' : θ < 1/2) (a : Word l) :
    ((univ.filter fun b => errors a b ≤ θ*l).card : ℝ) ≤ exp (l * binEntropy θ) := by
  let f (i : Fin l) (b : Bool) := exp (log (1-θ) + (log θ-log (1-θ))*miss (a i) b)
  have hθ1 : 0 < 1-θ := by linarith
  have prob (i) : ∑ b, f i b = 1 := by
    rw [Fintype.sum_bool]; unfold f miss
    cases a i <;> simp [exp_log hθ1, exp_log hθ, add_sub_cancel, sub_add_cancel]
  have total : ∑ b : Word l, ∏ i, f i (b i) = 1 := by
    rw [← Fintype.prod_sum f]; simp only [prob,prod_const_one]
  let E := univ.filter fun b => errors a b ≤ θ*l
  have bound (b : Word l) (hb : b ∈ E) : exp (-(l*binEntropy θ)) ≤ ∏ i, f i (b i) := by
    unfold f
    rw [← exp_sum, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, exp_le_exp, binEntropy, log_inv, log_inv]
    have h := mul_le_mul_of_nonpos_left (mem_filter.mp hb).2
      (sub_nonpos.mpr (log_le_log hθ (by linarith) : log θ ≤ log (1-θ)))
    unfold errors at h; linarith
  have H := (sum_le_sum bound).trans (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (fun b _ _ => prod_nonneg fun i _ => (exp_pos _).le))
  rw [sum_const, nsmul_eq_mul, total, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at H
  exact H

/-- Prime candidates are counted as strings; no distributional assertion
about individual bits of primes is used. -/
theorem false_hits (hθ : 0 < θ) (hθ' : θ < 1/2) (z : Positions l k) (a : Word l) :
    (((primes k).filter (fun r => errors a (target z r) ≤ θ*l)).card : ℝ) ≤
      2^k * exp (-(l*entropyGap θ)) := by
  let U := (primes k).filter fun r => errors a (target z r) ≤ θ*l
  let E := univ.filter fun b => errors a b ≤ θ*l
  let Rest := {i : Fin k // i ∉ Set.range z}
  let F : ↥U → ↥E × (Rest → Bool) := fun r =>
    (⟨target z r.val,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp r.property).2⟩⟩,
     fun i => r.val.testBit i.val)
  have inj : Function.Injective F := by
    intro r s h
    apply Subtype.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · by_cases hr : (⟨i,hi⟩ : Fin k) ∈ Set.range z
      · obtain ⟨j,hj⟩ := hr
        have he : r.val.testBit (z j) = s.val.testBit (z j) :=
          congrFun (congrArg (fun t : ↥E × (Rest → Bool) => t.1.val) h) j
        simpa only [hj] using he
      · exact congrFun (congrArg Prod.snd h) (⟨⟨i,hi⟩,hr⟩ : Rest)
    · have hw (u : ↥U) : u.val.testBit i = false := Nat.testBit_lt_two_pow
        ((mem_primes (mem_filter.mp u.property).1).2.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hw,hw]
  have hc : Fintype.card Rest = k-l := by
    unfold Rest
    rw [Fintype.card_subtype_compl (fun i => i ∈ Set.range z)]
    change Fintype.card (Fin k) - Fintype.card (Set.range z) = _
    rw [Fintype.card_range z, Fintype.card_fin, Fintype.card_fin]
  have h := Fintype.card_le_of_injective F inj
  rw [Fintype.card_prod, Fintype.card_fun, hc, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe] at h
  have hl : l ≤ k := by simpa using Fintype.card_le_of_injective _ z.injective
  calc
    _ ≤ (E.card : ℝ) * 2^(k-l) := by exact_mod_cast h
    _ ≤ exp (l * binEntropy θ) * 2^(k-l) := mul_le_mul_of_nonneg_right (error_ball hθ hθ' a) (by positivity)
    _ = _ := by
      rw [show -(l*entropyGap θ) = l*binEntropy θ - l*log 2 by unfold entropyGap; ring,
        exp_sub, exp_nat_mul (log 2), exp_log (by norm_num : (0:ℝ)<2)]
      have H : (2:ℝ)^(k-l)*2^l = 2^k := by rw [← pow_add, Nat.sub_add_cancel hl]
      field_simp; rw [← H]

private def cost (T : Finset ℕ) (z : Positions w k) (f : Fin w → Signal) :=
  ∑ x ∈ T, errors (fun i => f i x) (target z x.minFac)

private theorem sample_cost (T : Finset ℕ) (z : Positions w k) (f : Fin w → Signal)
    (hl : 0 < l) (hw : l ≤ w) :
    ∃ e : Positions l w, (w:ℝ) * cost T (e.trans z) (fun i => f (e i)) ≤ l * cost T z f := by
  let : NeZero w := ⟨(hl.trans_le hw).ne'⟩
  let e (j : Fin w) := (Fin.castLEEmb hw).trans (Equiv.addRight j).toEmbedding
  let A (j : Fin w) := cost T ((e j).trans z) (fun i => f (e j i))
  let u (i : Fin w) (x : ℕ) := miss (f i x) (target z x.minFac i)
  have h : (∑ j, A j) = l * cost T z f := by
    change (∑ j, ∑ x ∈ T, ∑ i, u (e j i) x) = l * ∑ x ∈ T, ∑ i, u i x
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro x _; rw [sum_comm]
    have he (i : Fin l) : ∑ j, u (e j i) x = ∑ j, u j x :=
      Equiv.sum_comp (Equiv.addLeft (Fin.castLE hw i)) (fun j => u j x)
    simp [he]
  have H : ∑ j, (w:ℝ)*A j ≤ ∑ _ : Fin w, (l:ℝ)*cost T z f := by
    rw [← mul_sum,h]; simp
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty H
  exact ⟨e j,hj⟩

private theorem choose_word {z : Positions w k} {out : Bool × Fin w → Signal}
    (hs : Recovers n z ρ δ out) :
    ∃ b, δ * (promise n k).card ≤ 2 * ((hits n z ρ (fun i => out (b,i))).card : ℝ) := by
  let T b := hits n z ρ (fun i => out (b,i))
  have h : δ * (promise n k).card ≤ (T true).card + ((T false).card : ℝ) := by
    refine hs.trans ?_
    norm_cast
    refine (card_le_card ?_).trans (card_union_le (T true) (T false))
    intro x hx
    obtain ⟨hx,b,hb⟩ := mem_filter.mp hx
    cases b
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,hb⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hb⟩)
  by_cases hh : ((T true).card : ℝ) ≤ (T false).card
  · exact ⟨false,by change _ ≤ 2*((T false).card : ℝ); linarith⟩
  · exact ⟨true,by change _ ≤ 2*((T true).card : ℝ); linarith⟩

/-- Keep a fixed, positive fraction of success. All errors are charged on
successful inputs only, not against the much larger ambient population. -/
theorem polynomial_hits [Fact p.Prime] {z : Positions w k} {out : Bool × Fin w → Signal}
    (hc : Circuit p n S d out) (hs : Recovers n z ρ δ out)
    (hl : 0 < l) (hw : l ≤ w) (H : ℕ) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hgap : ρ + 2 / (2:ℝ)^H ≤ θ) :
    ∃ (z' : Positions l k) (f : Fin l → Signal), (∀ i, BDeg p (@digits n) (degreeBound p S d H) (f i)) ∧
      δ * (promise n k).card ≤ 2 * 2^H * ((hits n z' θ f).card : ℝ) := by
  obtain ⟨b,hb⟩ := choose_word hs
  let g := fun i => out (b,i)
  let T := hits n z ρ g
  have hT : T ⊆ promise n k := filter_subset ..
  choose f hf he using fun i => hc.approx T H (b,i)
  let η := (1:ℝ) / 2^H
  have hcost : cost T z f ≤ (ρ+η)*w*T.card := by
    have orig : cost T z g ≤ ρ*w*T.card := by
      have h := sum_le_sum (s := T) (fun x hx => (mem_filter.mp (show x ∈ hits n z ρ g from hx)).2)
      rw [sum_const,nsmul_eq_mul,mul_comm] at h; exact h
    have hdiff : cost T z f - cost T z g ≤ η*w*T.card := by
      unfold cost errors
      rw [← sum_sub_distrib]; simp only [← sum_sub_distrib]; rw [sum_comm]
      calc
        _ ≤ ∑ _ : Fin w, η*T.card := by
          apply sum_le_sum; intro i _
          have hi : ((T.filter fun x => f i x ≠ g i x).card : ℝ) ≤ η*T.card := by
            unfold η; rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
            exact_mod_cast he i
          refine le_trans ?_ hi
          rw [← sum_boole]; apply sum_le_sum; intro x _
          by_cases h : f i x = g i x
          · simp [h]
          · rw [ite_eq_left h]; unfold miss; split_ifs <;> norm_num
        _ = _ := by simp; ring
    linarith
  obtain ⟨e,hsamp⟩ := sample_cost T z f hl hw
  let u := fun i => f (e i)
  let y := e.trans z
  let U := hits n y θ u
  have hup : cost T y u ≤ (θ-η)*l*T.card := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hl.trans_le hw : (0:ℝ) < w)
    have he' : ρ+η ≤ θ-η := by
      rw [div_eq_mul_inv] at hgap
      unfold η; rw [one_div]; linarith
    exact hsamp.trans ((mul_le_mul_of_nonneg_left hcost (by positivity)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right he' (by positivity : (0:ℝ) ≤ w*l*T.card)]))
  have hlo : θ*l * ((T.card : ℝ)-U.card) ≤ cost T y u := by
    have he' : (T.card : ℝ) - U.card ≤ (T \ U).card := by
      rw [sub_le_iff_le_add]
      norm_cast
      refine (card_le_card ?_).trans (card_union_le (T \ U) U)
      intro x hx; by_cases h : x ∈ U
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    apply le_trans (mul_le_mul_of_nonneg_left he' (by positivity))
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset : T \ U ⊆ T)
      (fun x _ _ => sum_nonneg (fun i _ => by unfold miss; split <;> norm_num)))
    apply sum_le_sum
    intro x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨hT ht,h⟩)
  have hret : η*T.card ≤ θ*U.card := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hl : (0:ℝ)<l)
    linarith only [hlo.trans hup]
  have hret' : (T.card:ℝ) ≤ 2^H*U.card := by
    have h := hret.trans (mul_le_of_le_one_left (by positivity) hθ')
    unfold η at h; rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity),mul_comm] at h
    exact h
  refine ⟨y,u,fun i => hf _,?_⟩
  change δ * _ ≤ 2*(T.card:ℝ) at hb
  change δ * _ ≤ 2 * 2^H * (U.card:ℝ)
  linarith

end
end ModularFactorBounds
