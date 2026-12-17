module
public import RankTest
public import LiftedMoment
public import WeightMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! Restrict both parts to small linear-sized subblocks. The average
fourth trace bound over all fixings suffices: no single fixing is assumed
to preserve either the norm or the density of primes. -/
@[expose] public section
namespace DivisorProfiles
open Finset Real GrowingBudget GrowingBudget.FreqModel
noncomputable section
variable {m s : ℕ} {A B : Finset (Fin m)}

abbrev SmallRows {m : ℕ} (A : Finset (Fin m)) := Fin 1 → Bits A

def tile (A B : Finset (Fin m)) (z : Input m) (u : SmallRows A) (v : Bits B) :=
  box A B z (u 0) v

def K (s : ℕ) (x : Input m) := centered (bin (1024*s)) (value x)

private theorem box_sum (hab : Disjoint A B) (f : Input m → ℝ) :
    (∑ z, ∑ u, ∑ v, f (tile A B z u v)) =
      (Fintype.card (SmallRows A):ℝ) * Fintype.card (Bits B) * ∑ z, f z := by
  let T := Input m × SmallRows A × Bits B
  let swap : T → T := fun p => (tile A B p.1 p.2.1 p.2.2,
    (fun _ i => p.1 i.val),fun i => p.1 i.val)
  have inv : Function.Involutive swap := by
    rintro ⟨z,u,v⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      by_cases h : i ∈ A <;> by_cases k : i ∈ B <;> simp [swap,tile,box,h,k]
    · funext j i
      have e : j = 0 := Subsingleton.elim _ _
      simp [swap,tile,box,e]
    · funext i
      have e : i.val ∉ A := fun h => disjoint_left.mp hab h i.property
      simp [swap,tile,box,e]
  have h := Fintype.sum_equiv (show T ≃ T from ⟨swap,swap,inv,inv⟩)
    (fun p => f (tile A B p.1 p.2.1 p.2.2)) (fun p => f p.1) (fun _ => rfl)
  simpa only [T,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum,mul_assoc] using h

structure Fits (A B : Finset (Fin m)) (s : ℕ) : Prop where
  disjoint : Disjoint A B
  left : A.card = 512*s
  right : B.card = 512*s
  min : 4 ≤ s
  max : 16384*s ≤ m
  log : 48*Real.log m ≤ s

private theorem exp2 (n : ℕ) : exp (n * log 2) = (2:ℝ)^n := by
  rw [exp_nat_mul,exp_log (by norm_num)]

private theorem overhead (h : Fits A B s) :
    (2:ℝ)^(48*s) * (exp (24 * log m) *
      (exp (-(B.card:ℝ)/8 * log 2) + exp (((B.card:ℝ)-1024*s)*log 2))) ≤ 1 := by
  have hs : (4:ℝ) ≤ s := by exact_mod_cast h.min
  have hb : (B.card:ℝ) = 512*s := by exact_mod_cast h.right
  have low := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg s)
  have e : exp (((B.card:ℝ)-1024*s)*log 2) ≤ exp (-(B.card:ℝ)/8 * log 2) := by
    rw [exp_le_exp]; apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add_right e _)
    (by positivity)) (by positivity)).trans ?_
  rw [← two_mul,← exp2,← exp_log (by norm_num : (0:ℝ) < 2)]
  simp only [log_exp,← exp_add,exp_le_one_iff,Nat.cast_mul,Nat.cast_ofNat,hb]
  linarith [h.log,log_two_le]

private theorem moment (h : Fits A B s) :
    (2:ℝ)^(48*s) * ∑ z : Input m, trace4 (lifted A B z (bin (1024*s)) 1) ≤
      (2:ℝ)^m * ((Fintype.card (SmallRows A):ℝ)*Fintype.card (Bits B))^2 := by
  have h1 := h.left; have h2 := h.right; have h3 := h.min; have h4 := h.max
  have hm := lifted_moment (t := 1) (h := 1) (d := 1024*s) A B h.disjoint (by omega) (by omega)
    (by decide) (by decide) (by omega) (by unfold binExp; omega)
  simp only [pow_one,Nat.cast_one,one_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at hm
  have ex : exp (2*((A.card:ℝ)+B.card)*log 2) =
      ((Fintype.card (SmallRows A):ℝ)*Fintype.card (Bits B))^2 := by
    simp only [SmallRows,Bits,Fintype.card_fun,Fintype.card_fin,pow_one,Fintype.card_bool,
      Fintype.card_coe,Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_mul]
    rw [← exp2]; push_cast; congr 1; ring
  rw [ex] at hm
  refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans ?_
  rw [mul_assoc ((2:ℝ)^m * _),mul_left_comm]
  apply mul_le_of_le_one_right (by positivity)
  simpa only [neg_div,neg_mul] using overhead h

private theorem arithmetic {X D R T L : ℝ} (hx : 0 < X) (hd : 0 < D) (hr : 0 < R)
    (h : R^48*T ≤ X*D^2)
    (hL : (D*L)^4 ≤ X^3 * ((R^5)^4 * T * (D*(R^6)^2)^2)) :
    |L| ≤ X/R := by
  rw [le_div_iff₀ hr]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hx.le
  rw [mul_pow,Even.pow_abs (by decide : Even 4)]
  apply le_of_mul_le_mul_left _ (show 0 < D^4 by positivity)
  calc
    _ = R^4*(D*L)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)
    _ = X^3 * D^2 * (R^48*T) := by ring
    _ ≤ X^3 * D^2 * (X*D^2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem small_test (h : Fits A B s) (F : Input m → ℝ)
    (hr : ∀ z, RankLE (fun u v => F (tile A B z u v)) ((2^s)^5))
    (hb : ∀ x, |F x| ≤ ((2:ℝ)^s)^6) :
    |∑ x, K s x * F x| ≤ (2:ℝ)^m / 2^s := by
  let D := (Fintype.card (SmallRows A):ℝ)*Fintype.card (Bits B)
  let M := fun z => lifted A B z (bin (1024*s)) 1
  let T := ∑ z, trace4 (M z)
  let g := fun z u v => F (tile A B z u v)
  have hd : 0 < D := by unfold D; positivity
  have hm : ((2:ℝ)^s)^48 * T ≤ 2^m * D^2 := by rw [← pow_mul,mul_comm s]; exact moment h
  apply arithmetic (by positivity) hd (by positivity) hm
  have eq : D * (∑ x, K s x * F x) = ∑ z, corr (M z) (g z) := by
    rw [← show (∑ z, ∑ u, ∑ v, K s (tile A B z u v) * F (tile A B z u v)) = _
      from box_sum h.disjoint (fun x => K s x * F x)]
    simp [corr,M,lifted,g,K,tile]
  rw [eq]
  apply (fourth_sum univ _).trans
  have card : ((univ : Finset (Input m)).card:ℝ) = 2^m := by simp [Input]
  rw [card]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold T
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun z _ => ?_
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using rank_corr (M z) (hr z) (fun u v => hb _)

private theorem weight_rank (h : Disjoint A B) (z : Input m) (R : ℕ) :
    RankLE (fun u v => Sieve.weight R (value (tile A B z u v))) (R^4) := by
  let f (u : SmallRows A) (v : Bits B) :=
    ∑ d ∈ Icc 1 R, if d ∣ value (tile A B z u v) then Sieve.coeff R d*d else 0
  have a : RankLE f (R*R) := by
    let I := Icc 1 R
    let L (u : SmallRows A) := 2^m + outside (A ∪ B)ᶜ z + bitSum A (u 0)
    refine ⟨↥I × Fin R,inferInstance,by simp [I],
      fun i u => if L u % i.1.val = i.2.val then Sieve.coeff R i.1.val * i.1.val else 0,
      fun i v => if i.1.val ∣ i.2.val + bitSum B v then 1 else 0,fun u v => ?_⟩
    rw [Fintype.sum_prod_type]
    unfold f
    rw [← sum_attach I]
    apply sum_congr rfl; intro d _
    have hd := mem_Icc.mp d.property
    let i : Fin R := ⟨L u % d.val,(Nat.mod_lt _ hd.1).trans_le hd.2⟩
    rw [sum_eq_single i]
    · have iff : d.val ∣ value (tile A B z u v) ↔ d.val ∣ i.val + bitSum B v := by
        rw [tile,value_box h]
        simp [i,L,Nat.dvd_iff_mod_eq_zero,Nat.add_mod]
      simp only [i,ite_true,mul_ite,mul_one,mul_zero]
      exact if_congr iff rfl rfl
    · intro j _ hj
      dsimp only
      rw [ite_eq_right (show L u % d.val ≠ j.val from fun e => hj (Fin.ext e.symm)),zero_mul]
    · simp
  rw [show R^4 = (R*R)*(R*R) by ring]
  simpa only [Sieve.weight,sq,f] using a.mul a

theorem weighted_test (h : Fits A B s) (F : Input m → ℝ)
    (hr : ∀ z, RankLE (fun u v => F (tile A B z u v)) (2^s)) (hb : ∀ x, |F x| ≤ 1) :
    |∑ x, K s x * (Sieve.weight (2^s) (value x) * F x)| ≤ (2:ℝ)^m / 2^s := by
  refine small_test h _ (fun z => ?_) (fun x => ?_)
  · rw [pow_succ _ 4]
    exact (weight_rank h.disjoint z _).mul (hr z)
  · rw [abs_mul,abs_of_nonneg (Sieve.weight_nonneg _ _)]
    exact (mul_le_of_le_one_right (Sieve.weight_nonneg _ _) (hb _)).trans
      (by simpa using Sieve.weight_le (2^s) (value x))

#print axioms weighted_test
end
end DivisorProfiles
