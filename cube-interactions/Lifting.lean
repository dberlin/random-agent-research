module
public import Counting
public import Mathlib.Combinatorics.Colex
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace CubeInteractions
open Finset
open scoped Classical
variable {r : ℕ} {I : Type} [DecidableEq I] [Fintype I]

def idx (i : I) := ((Fintype.equivFin I) i).val
def weight (i : I) : ℝ := 2 ^ idx i

def pack (π : I → Fin r) (x : Finset I) (k : Fin r) : ℝ :=
  ∑ i ∈ x, if π i = k then weight i else 0

def lift (π : I → Fin r) (x : Finset I) : Vec r
  | none => ∑ k, (pack π x k)^2
  | some k => pack π x k

def same (π : I → Fin r) (i j : I) : Prop := i ≠ j ∧ π i = π j

omit [DecidableEq I] in
private theorem pack_injective (π : I → Fin r) : Function.Injective (pack π) := by
  have inj : Function.Injective (idx : I → ℕ) := fun _ _ e =>
    (Fintype.equivFin I).injective (Fin.ext e)
  have total (x : Finset I) : ∑ k, pack π x k = ((∑ j ∈ x.image idx, 2^j : ℕ) : ℝ) := by
    unfold pack
    rw [sum_comm, sum_image inj.injOn]
    simp [weight]
  intro x y h
  have e := congrArg (fun z : Fin r → ℝ => ∑ k, z k) h
  change ∑ k, pack π x k = ∑ k, pack π y k at e
  rw [total,total] at e
  exact (image_injective inj) ((geomSum_injective (n := 2) le_rfl) (Nat.cast_injective (R := ℝ) e))

private def price (a : Fin r → ℝ) : Vec r →ₗ[ℝ] ℝ where
  toFun v := v none - ∑ k, 2*a k*v (some k)
  map_add' x y := by simp [mul_add,sum_add_distrib]; ring
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_sum]
    congr 1
    exact sum_congr rfl fun k _ => by ring

omit [DecidableEq I] in
theorem lift_exposed (π : I → Fin r) : Exposed (lift π) := by
  intro x
  refine ⟨price (pack π x),fun y ne => ?_⟩
  have h : 0 < ∑ k, (pack π y k - pack π x k)^2 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp ((pack_injective π).ne ne)
    exact sum_pos' (fun i _ => sq_nonneg _) ⟨k,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hk)⟩
  apply sub_pos.mp
  convert h using 1
  change ((∑ k, (pack π y k)^2) - ∑ k, 2*pack π x k*pack π y k) -
    ((∑ k, (pack π x k)^2) - ∑ k, 2*pack π x k*pack π x k) = _
  simp only [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem lift_local (π : I → Fin r) : Respects (lift π) (same π) := by
  intro i j hij h x hi hj
  have diff : π i ≠ π j := fun e => h ⟨hij,e⟩
  have calc1 (k : Fin r) (f : ℝ → ℝ) :
      f (pack π (insert i (insert j x)) k) - f (pack π (insert j x) k) =
        f (pack π (insert i x) k) - f (pack π x k) := by
    have hn : i ∉ insert j x := by simp [hi,hij]
    unfold pack
    rw [sum_insert hn,sum_insert hj,sum_insert hi]
    by_cases e : π i = k
    · simp [show π j ≠ k from e ▸ diff.symm]
    · simp [e]
  funext k
  cases k with
  | none =>
    simp only [Pi.sub_apply,lift,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => calc1 i (fun t => t^2)
  | some k => exact calc1 k id

abbrev Bits (s : Fin r → ℕ) := Σ j, Fin (s j)

theorem part_cost (s : Fin r → ℕ) :
    arcs (same (Sigma.fst : Bits s → Fin r)) univ + Fintype.card (Bits s) = ∑ j, (s j)^2 := by
  let π : Bits s → Fin r := Sigma.fst
  have row (i : Bits s) : (∑ j : Bits s, if same π i j then 1 else 0) + 1 = s (π i) := by
    calc
      _ = ∑ j : Bits s, ((if same π i j then 1 else 0) + (if i = j then 1 else 0)) := by
        rw [sum_add_distrib]; simp
      _ = ∑ j : Bits s, if π i = π j then 1 else 0 := by
        refine sum_congr rfl fun j _ => ?_
        by_cases e : i = j <;> simp [same,e]
      _ = s (π i) := by
        rw [Fintype.sum_sigma, sum_eq_single (π i)]
        · simp [π]
        · intro j _ e
          exact sum_eq_zero fun k _ => ite_eq_right (Ne.symm e)
        · simp
  have q := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_add_distrib] at q
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,arcs,π] using
    q.trans (show ∑ i : Bits s, s (π i) = ∑ j, (s j)^2 by simp [Bits,Fintype.sum_sigma,π,sq])

/-- The first remainder blocks take one extra bit. -/
theorem balanced (t m : ℕ) (hm : m ≤ r) :
    ∃ s : Fin r → ℕ, Fintype.card (Bits s) = r*t+m ∧
      arcs (same (Sigma.fst : Bits s → Fin r)) univ + r*t*(t+1) = 2*t*(r*t+m) := by
  let B : Finset (Fin r) := univ.filter fun i => i.val < m
  have cb : B.card = m := by
    have e : B.image Fin.val = range m := by
      ext k
      simp only [B,mem_image,mem_filter,mem_univ,true_and,mem_range]
      exact ⟨fun ⟨i,h,e⟩ => e ▸ h, fun h => ⟨⟨k,lt_of_lt_of_le h hm⟩,h,rfl⟩⟩
    rw [← card_image_of_injective B Fin.val_injective,e,card_range]
  let s := fun i : Fin r => t + if i ∈ B then 1 else 0
  have cnt : Fintype.card (Bits s) = r*t+m := by
    simp [Bits,Fintype.card_sigma,s,sum_add_distrib,cb]
  refine ⟨s,cnt,?_⟩
  have sqs : ∑ j, (s j)^2 = r*t^2 + m*(2*t+1) := by
    calc
      _ = ∑ j : Fin r, (t^2 + (if j ∈ B then 1 else 0)*(2*t+1)) := by
        refine sum_congr rfl fun j _ => ?_
        by_cases e : j ∈ B <;> simp [s,e]
        ring
      _ = _ := by rw [sum_add_distrib,← sum_mul,← card_filter]; simp [cb]
  have q := part_cost s
  rw [cnt,sqs] at q
  nlinarith
end CubeInteractions
