import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Weighted local-to-global transfer for a common perturbation kernel. -/
namespace LocalAcceptance
open Finset

/-- A lower bound on the sum of bin counts forces many distinct rows. -/
theorem distinct_rows {X : Type} (U : Finset X) (count : X → ℕ) (B : ℕ) (q : ℝ)
    (cap : ∀ x ∈ U, count x ≤ B) (mass : q ≤ ∑ x ∈ U, (count x : ℝ)) :
    q ≤ ((U.filter fun x => 0 < count x).card : ℝ) * B := by
  apply mass.trans
  calc
    _ ≤ ∑ x ∈ U, (if 0 < count x then (B : ℝ) else 0) := by
      refine sum_le_sum fun x hx => ?_
      by_cases h : 0 < count x
      · rw [ite_eq_left h]; exact_mod_cast cap x hx
      · simp [Nat.eq_zero_of_not_pos h]
    _ = _ := by rw [← sum_filter]; simp

/-- Each column has mass at most one, even after restricting to the
accepted anchors. The exceptional anchors need not have disjoint balls. -/
theorem global_count {X : Type} [DecidableEq X] (P E bad : Finset X)
    (Q : X → X → ℝ) (δ : ℝ) (nonneg : ∀ x y, 0 ≤ Q x y)
    (column : ∀ y ∈ E, ∑ x ∈ P, Q x y ≤ 1)
    (hit : ∀ x ∈ P, x ∉ bad → δ ≤ ∑ y ∈ E, Q x y) :
    ((P \ bad).card : ℝ) * δ ≤ E.card := by
  calc
    _ = ∑ _x ∈ P \ bad, δ := by simp
    _ ≤ ∑ x ∈ P \ bad, ∑ y ∈ E, Q x y := sum_le_sum fun x hx =>
      hit x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
    _ ≤ ∑ x ∈ P, ∑ y ∈ E, Q x y := sum_le_sum_of_subset_of_nonneg
      sdiff_subset fun x _ _ => sum_nonneg fun y _ => nonneg x y
    _ ≤ ∑ _y ∈ E, (1 : ℝ) := by rw [sum_comm]; exact sum_le_sum column
    _ = _ := by simp

/-- Average over the randomness *before* counting columns. With one
kernel, the cost is the number of positive inputs, not the cube size. -/
theorem randomized {X S : Type} (P D : Finset X) (seeds : Finset S)
    (Q : X → X → ℝ) (w : S → ℝ) (err : S → X → ℝ) (good : S → ℝ) (δ β : ℝ)
    (Qpos : ∀ x y, 0 ≤ Q x y) (wpos : ∀ s ∈ seeds, 0 ≤ w s) (bpos : 0 ≤ β)
    (row : ∀ x ∈ P, ∑ y ∈ D, Q x y ≤ 1)
    (point : ∀ y ∈ D, ∑ s ∈ seeds, w s * err s y ≤ β)
    (hit : ∀ s ∈ seeds, δ * good s ≤ ∑ x ∈ P, ∑ y ∈ D, Q x y * err s y) :
    δ * (∑ s ∈ seeds, w s * good s) ≤ (P.card : ℝ) * β := by
  have one (x : X) (hx : x ∈ P) :
      ∑ s ∈ seeds, ∑ y ∈ D, w s * (Q x y * err s y) ≤ β := by
    rw [sum_comm]
    calc
      _ ≤ ∑ y ∈ D, Q x y * β := by
        refine sum_le_sum fun y hy => ?_
        have hb := mul_le_mul_of_nonneg_left (point y hy) (Qpos x y)
        rw [mul_sum] at hb
        simpa only [mul_left_comm (Q x y)] using hb
      _ ≤ β := by rw [← sum_mul]; simpa using mul_le_mul_of_nonneg_right (row x hx) bpos
  rw [mul_sum]
  calc
    _ ≤ ∑ s ∈ seeds, ∑ x ∈ P, ∑ y ∈ D, w s * (Q x y * err s y) := by
      refine sum_le_sum fun s hs => ?_
      have hb := mul_le_mul_of_nonneg_left (hit s hs) (wpos s hs)
      rw [mul_left_comm δ]
      simpa only [mul_sum] using hb
    _ ≤ ∑ _x ∈ P, β := by rw [sum_comm]; exact sum_le_sum one
    _ = _ := by simp

#print axioms distinct_rows
#print axioms global_count
#print axioms randomized
end LocalAcceptance
