module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace SignedRepair
open Finset

variable {X : Type}

def negMass (s : Finset X) (w : X → ℚ) : ℚ := ∑ x ∈ s, max (-w x) 0

def eval (s : Finset X) (w h : X → ℚ) : ℚ := ∑ x ∈ s, w x * h x

/-- A row with negative score matters only when its weight is positive. -/
theorem lower (s : Finset X) (w h : X → ℚ) {M : ℚ}
    (upper : ∀ x ∈ s, h x ≤ M) (support : ∀ x ∈ s, 0 < w x → 0 ≤ h x) :
    -(M * negMass s w) ≤ eval s w h := by
  unfold negMass eval
  rw [mul_sum, ← sum_neg_distrib]
  apply sum_le_sum
  intro x hx
  rcases le_or_gt (w x) 0 with hn | hp
  · rw [max_eq_left (neg_nonneg.mpr hn)]
    linarith only [mul_le_mul_of_nonpos_left (upper x hx) hn]
  · rw [max_eq_right (neg_nonpos.mpr hp.le), mul_zero, neg_zero]
    exact mul_nonneg hp.le (support x hx hp)

theorem extract (s : Finset X) (w h : X → ℚ) {M : ℚ} (hm : 0 < M)
    (upper : ∀ x ∈ s, h x ≤ M) (fixed : eval s w h = -M) (gain : negMass s w < 1) :
    ∃ x ∈ s, 0 < w x ∧ h x < 0 := by
  by_contra! hno
  have bound := lower s w h upper hno
  linarith only [bound, fixed, mul_lt_mul_of_pos_left gain hm]

/-- A drift allowance D for the separating statistic limits the improvement. -/
theorem drift (s : Finset X) (w h : X → ℚ) {M D : ℚ}
    (range : ∀ x ∈ s, 0 ≤ h x ∧ h x ≤ M) (err : eval s w h ≤ -M + D) :
    M * (1 - negMass s w) ≤ D := by
  have bound := lower s w h (M := M) (fun x hx => (range x hx).2) (fun x hx _ => (range x hx).1)
  linarith only [bound, err]

/-- Simultaneous correction of every supplied moment, including mass. -/
theorem repair {I : Type} (s : Finset X) (e : X → I → ℚ) (z y : X)
    (a : X → ℚ) (C M : ℚ) (hm : 0 ≤ M) (room : ∀ x ∈ s, a x ≤ C)
    (cert : ∀ i, ∑ x ∈ s, a x * e x i = e z i + M * e y i) :
    (∀ x ∈ s, 0 ≤ C - a x) ∧ 0 ≤ M ∧
    ∀ i, (∑ x ∈ s, (C - a x) * e x i) + M * e y i = (∑ x ∈ s, C * e x i) - e z i := by
  refine ⟨fun x hx => sub_nonneg.mpr (room x hx), hm, ?_⟩
  intro i
  simp only [sub_mul, sum_sub_distrib, cert]
  ring

/-- The empty 00 row, empty 01 row and 01 singletons control the deleted row. -/
theorem gram (s : Finset X) (v : X → ℚ) (a b : ℚ) :
    (a + ∑ x ∈ s, (v x - b)) ^ 2 ≤
      (1 + 2 * (s.card : ℚ)) * (a ^ 2 + ∑ x ∈ s, (v x ^ 2 + b ^ 2)) := by
  have step (t : ℚ) :
      0 ≤ (a - t)^2 + ∑ x ∈ s, ((v x - t)^2 + (b + t)^2) :=
    add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  let n : ℚ := 1 + 2 * (s.card : ℚ)
  let u := a + ∑ x ∈ s, (v x - b)
  have hn : 0 < n := by
    have h : (0 : ℚ) ≤ s.card := Nat.cast_nonneg _
    unfold n; linarith
  have bound (t : ℚ) : 0 ≤ (a^2 + ∑ x ∈ s, (v x ^ 2 + b ^ 2)) - 2*t*u + n*t^2 := by
    have split (x : X) : (v x - t)^2 + (b + t)^2 = (v x ^ 2 + b ^ 2) - 2*t*(v x - b) + 2*t^2 := by ring
    have h := step t
    simp only [split, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
    unfold u n
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
    linarith only [h]
  have h := mul_nonneg hn.le (bound (u/n))
  have he (v' : ℚ) : n * (v' - 2 * (u/n) * u + n * (u/n)^2) = n*v' - u^2 := by
    calc
      _ = n*v' - 2 * (u/n*n) * u + (u/n*n)^2 := by ring
      _ = _ := by rw [div_mul_cancel₀ u hn.ne']; ring
  rw [he] at h
  exact sub_nonneg.mp h

#print axioms lower
#print axioms extract
#print axioms drift
#print axioms repair
#print axioms gram
end SignedRepair
