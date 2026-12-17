module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite parts of the simultaneous restriction and randomized rectangle arguments.
The functions in `simultaneous` are evaluated on full inputs, not on a fixed
choice of outside digits. In `error_charge` the cover can depend on the seed. -/
@[expose] public section
namespace RandomizedDivisorBounds
open Finset

/-- The numerator choices for a fixed small-frequency sum are a fiber
of the addition map. Translation identifies every fiber with the given one. -/
theorem frequency_fiber {t M : ℕ} [NeZero M] (l : Fin t → ℕ) [∀ i, NeZero (l i)]
    (f : ((i : Fin t) → ZMod (l i)) →+ ZMod M) (onto : Function.Surjective f)
    (b : ZMod M) :
    M * (univ.filter fun a => f a = b).card = ∏ i, l i := by
  classical
  have same (c : ZMod M) : (univ.filter fun a => f a = c).card =
      (univ.filter fun a => f a = b).card := by
    obtain ⟨v, hv⟩ := onto (b - c)
    refine card_bij' (fun a _ => a + v) (fun a _ => a - v) ?_ ?_
      (fun a _ => add_sub_cancel_right a v) (fun a _ => sub_add_cancel a v)
    · intro a ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_add, (mem_filter.mp ha).2, hv, add_comm, sub_add_cancel]
    · intro a ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [map_sub, (mem_filter.mp ha).2, hv, sub_sub_cancel]
  have total := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f)
    (fun a _ => mem_univ (f a))
  rw [sum_const_nat (fun c _ => same c)] at total
  simpa only [card_univ, Fintype.card_pi, ZMod.card] using total.symm

/-- A squarefree modulus tuple is encoded by the set of slots using each
prime. With v p = 1/p its weight is the reciprocal of the joint lcm.
The allowed codes may be restricted by arbitrary size cutoffs. -/
theorem reciprocal_lcm_bound {P : Type} [Fintype P] [DecidableEq P] (t : ℕ)
    (allowed : Finset (P → Finset (Fin t))) (v : P → ℝ) (hv : ∀ p, 0 ≤ v p) :
    (∑ a ∈ allowed, ∏ p, if a p = ∅ then (1 : ℝ) else v p) ≤
      ∏ p, (1 + (2^t - 1) * v p) := by
  classical
  let w := fun (p : P) (a : Finset (Fin t)) => if a = ∅ then (1 : ℝ) else v p
  have local_sum (p : P) : (∑ a, w p a) = 1 + (2^t - 1) * v p := by
    have split (a : Finset (Fin t)) :
        w p a = v p + if a = ∅ then 1 - v p else 0 := by
      by_cases h : a = ∅ <;> simp [w, h]
    simp only [split, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ,
      Fintype.card_finset, Fintype.card_fin, sum_ite_eq', mem_univ, ite_true,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  calc
    _ ≤ ∑ a : P → Finset (Fin t), ∏ p, w p (a p) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro a _ _
      apply prod_nonneg
      intro p _
      by_cases h : a p = ∅ <;> simp [h, hv p]
    _ = _ := by rw [← Fintype.prod_sum w]; simp_rw [local_sum]

variable {X I C : Type} [Fintype X] [Fintype I] [Fintype C]

/-- A threshold can depend on the choice of positions. After normalizing each
moment by its threshold, the exceptional input set is common to all choices. -/
theorem simultaneous (moment : I → X → ℝ) (budget : I → ℝ)
    (nonneg : ∀ i x, 0 ≤ moment i x)
    (bound : ∀ i, ∑ x, moment i x ≤ budget i) :
    ∃ bad : Finset X, (bad.card : ℝ) ≤ ∑ i, budget i ∧
      ∀ x ∉ bad, ∀ i, moment i x < 1 := by
  classical
  let bad := univ.filter fun x => ∃ i, 1 ≤ moment i x
  refine ⟨bad, ?_, ?_⟩
  · calc
      _ = ∑ _x ∈ bad, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ bad, ∑ i, moment i x := by
        apply sum_le_sum
        intro x hx
        obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
        exact hi.trans (single_le_sum (f := fun j => moment j x)
          (fun j _ => nonneg j x) (mem_univ i))
      _ ≤ ∑ x, ∑ i, moment i x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => sum_nonneg (fun i _ => nonneg i x))
      _ = ∑ i, ∑ x, moment i x := sum_comm
      _ ≤ _ := sum_le_sum (fun i _ => bound i)
  · intro x hx i
    exact lt_of_not_ge (fun h => hx (mem_filter.mpr ⟨mem_univ x, i, h⟩))

variable [DecidableEq X]

/-- Count repetitions: different rectangles may contain the same input. -/
def overlap (cover : I → Finset X) (x : X) : ℝ :=
  ∑ i, if x ∈ cover i then (1 : ℝ) else 0

private theorem sum_cover (cover : I → Finset X) (w : X → ℝ) :
    ∑ i, ∑ x ∈ cover i, w x = ∑ x, overlap cover x * w x := by
  simp only [overlap, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset I))]
  simp [sum_ite_mem]

/-- Charge positive mass only at inputs actually accepted. The slack is
charged at most `L` times on the whole input space. -/
theorem cover_charge (cover : I → Finset X) (y z acc : X → ℝ) (L ξ : ℝ)
    (slack : 0 ≤ ξ) (accept : ∀ x, acc x ≤ 1)
    (mult : ∀ x, overlap cover x ≤ L * acc x) (cap : 0 ≤ L)
    (sign : ∀ x, y x ≤ max (z x) 0 - z x)
    (disc : ∀ i, -(∑ x ∈ cover i, z x) ≤ (cover i).card * ξ) :
    ∑ i, ∑ x ∈ cover i, y x ≤ L * (∑ x, acc x * max (z x) 0) +
      L * Fintype.card X * ξ := by
  calc
    _ ≤ ∑ i, ∑ x ∈ cover i, (max (z x) 0 + ξ) := by
      apply sum_le_sum
      intro i _
      have h := sum_le_sum (s := cover i) (fun x _ => sign x)
      rw [sum_sub_distrib] at h
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      linarith [disc i]
    _ = ∑ x, overlap cover x * (max (z x) 0 + ξ) := sum_cover _ _
    _ ≤ ∑ x, (L * (acc x * max (z x) 0) + L * ξ) := by
      apply sum_le_sum
      intro x _
      have h := mult x
      have h' := h.trans (mul_le_of_le_one_right cap (accept x))
      rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right h (le_max_right _ _))
        (mul_le_mul_of_nonneg_right h' slack)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ]
      ring

omit [DecidableEq X] in
/-- Averaging over a finite law costs only the pointwise error where the
weight is strictly positive. No bound on gap inputs is needed here. -/
private theorem average_weight (law : C → ℝ) (a : C → X → ℝ) (w : X → ℝ) (ε : ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (herr : ∀ x, 0 < w x → ∑ c, law c * a c x ≤ ε) :
    ∑ c, law c * (∑ x, a c x * w x) ≤ ε * ∑ x, w x := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_mul]
  rcases (hw x).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_right (herr x h) (hw x)

/-- Finite form of (6) with arbitrary additive loss `loss`, in counting
rather than probability units. Use `L = 2k`, `loss = |Y|/8` in the paper.
`y` may be the indicator of any chosen subset of the prescribed YES inputs. -/
theorem error_charge (law : C → ℝ) (acc : C → X → ℝ) (cover : C → I → Finset X)
    (y z : X → ℝ) (L ε ξ loss : ℝ)
    (prob : ∀ c, 0 ≤ law c) (total : ∑ c, law c = 1)
    (hy : ∀ x, 0 ≤ y x) (sign : ∀ x, y x ≤ max (z x) 0 - z x)
    (accept : ∀ c x, acc c x ≤ 1) (cap : 0 ≤ L) (slack : 0 ≤ ξ)
    (yes : ∀ x, 0 < y x → 1 - ε ≤ ∑ c, law c * acc c x)
    (no : ∀ x, 0 < z x → ∑ c, law c * acc c x ≤ ε)
    (mult : ∀ c x, overlap (cover c) x ≤ L * acc c x)
    (disc : ∀ c i, -(∑ x ∈ cover c i, z x) ≤ (cover c i).card * ξ)
    (kept : ∀ c, (∑ x, acc c x * y x) / 2 - loss ≤ ∑ i, ∑ x ∈ cover c i, y x) :
    (1 - ε) * (∑ x, y x) / 2 - loss ≤
      L * (ε * (∑ x, max (z x) 0) + Fintype.card X * ξ) := by
  have hp : (1 - ε) * (∑ x, y x) ≤ ∑ c, law c * (∑ x, acc c x * y x) := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm (s := (univ : Finset C)) (t := (univ : Finset X))]
    apply sum_le_sum
    intro x _
    rw [← sum_mul]
    rcases (hy x).eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_right (yes x h) (hy x)
  have hn := average_weight law acc (fun x => max (z x) 0) ε
    (fun _ => le_max_right _ _) (fun x hx => no x (by simpa using hx))
  have havg := sum_le_sum (s := (univ : Finset C)) (fun c _ =>
    mul_le_mul_of_nonneg_left ((kept c).trans
      (cover_charge (cover c) y z (acc c) L ξ slack (accept c) (mult c) cap sign (disc c))) (prob c))
  simp only [mul_sub, mul_div_assoc', mul_add, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, total, one_mul] at havg
  simp only [div_eq_mul_inv, ← sum_mul] at havg
  rw [← div_eq_mul_inv] at havg
  have swap : (∑ c, law c * (L * ∑ x, acc c x * max (z x) 0)) =
      L * ∑ c, law c * ∑ x, acc c x * max (z x) 0 := by
    rw [mul_sum]
    exact sum_congr rfl (fun c _ => mul_left_comm _ _ _)
  rw [swap] at havg
  linarith only [hp, havg, mul_le_mul_of_nonneg_left hn cap]

#print axioms frequency_fiber
#print axioms reciprocal_lcm_bound
#print axioms simultaneous
#print axioms cover_charge
#print axioms error_charge
end RandomizedDivisorBounds
