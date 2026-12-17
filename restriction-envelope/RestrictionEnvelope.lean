import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Dyadic scale selection for the upper envelope of normalized conditional entropies. -/
namespace RestrictionEnvelope
open Finset

/-- Convexity at the left endpoint of a doubling interval, in normalized units. -/
theorem dyadic_charge {f g derivative tc : ℝ}
    (secant : derivative ≤ 2 * g - f) (identity : tc = derivative - f) :
    tc ≤ 2 * (g - f) := by linarith

/-- Total dyadic cost of one group of labels. -/
theorem total_charge (n : ℕ) (f t : ℕ → ℝ)
    (step : ∀ i < n, t i ≤ 2 * (f (i + 1) - f i)) (cap : f n ≤ 1) :
    ∑ i ∈ range n, t i ≤ 2 * (1 - f 0) := by
  calc
    _ ≤ ∑ i ∈ range n, 2 * (f (i + 1) - f i) :=
      sum_le_sum fun i hi => step i (mem_range.mp hi)
    _ = 2 * (f n - f 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ _ := by linarith

/-- At each scale the maximizing label may change. Only the charge of
that scale's maximizer is used; no union over the labels appears. -/
theorem select_scale {ι : Type} (B N : ℕ) (f t : ι → ℕ → ℝ) (best : ℕ → ι)
    (cost : ℕ → ℝ) (floor toll ε : ℝ)
    (winner : ∀ i a, f a i ≤ f (best i) i)
    (mono : ∀ a, Monotone (f a)) (cap : ∀ a i, f a i ≤ 1)
    (step : ∀ a i, t a i ≤ 2 * (f a (i + 1) - f a i))
    (expensive : ∀ i < B, f (best i) i < floor → toll ≤ cost i)
    (budget : ∑ i ∈ range B, cost i < B * toll)
    (nonneg : 0 ≤ ε) (long : 1 < floor * (1 + ε / 2) ^ N) :
    ∃ i, B ≤ i ∧ i < B + N ∧ floor ≤ f (best i) i ∧ t (best i) i ≤ ε * f (best i) i := by
  let F := fun i => f (best i) i
  have inc : Monotone F := fun i j h => (mono (best i) h).trans (winner j (best i))
  have start : floor ≤ F B := by
    by_contra! h
    apply budget.not_ge
    calc
      _ = ∑ _i ∈ range B, toll := by simp
      _ ≤ _ := sum_le_sum fun i hi => expensive i (mem_range.mp hi)
        (lt_of_le_of_lt (inc (mem_range.mp hi).le) h)
  by_contra none
  have growth : ∀ k ≤ N, floor * (1 + ε / 2) ^ k ≤ F (B + k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa using start
    | succ k ih =>
      intro hk
      have rangeB := Nat.le_add_right B k
      have rangeN : B + k < B + N := Nat.add_lt_add_left hk B
      have base := ih (Nat.le_of_succ_le hk)
      have high : ε * F (B + k) < t (best (B + k)) (B + k) :=
        lt_of_not_ge fun h => none ⟨_, rangeB, rangeN, start.trans (inc rangeB), h⟩
      have bound : t (best (B + k)) (B + k) ≤ 2 * (F (B + k + 1) - F (B + k)) := by
        have win : f (best (B + k)) (B + k + 1) ≤ F (B + k + 1) := winner _ _
        have st : t (best (B + k)) (B + k) ≤
            2 * (f (best (B + k)) (B + k + 1) - F (B + k)) := step _ _
        linarith
      rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
      have pos : 0 ≤ 1 + ε / 2 := by linarith
      apply (mul_le_mul_of_nonneg_right base pos).trans
      linarith
  exact long.not_ge ((growth N le_rfl).trans (cap _ _))

#print axioms dyadic_charge
#print axioms total_charge
#print axioms select_scale
end RestrictionEnvelope
