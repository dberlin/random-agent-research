module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Scalar estimates for the recursive search protocol. -/
namespace MissingWord
open Finset
noncomputable section

/-- Compression onto the uniform seed retains this much true amplitude.
The ideal reflection has flagged coefficient 3−4p, the identity has −1. -/
theorem compressed_gain {p ε u : ℝ} (hp : 0 ≤ p) (he : 0 ≤ ε) (hu : 0 ≤ u) :
    (3 - 4 * (p + ε)) * u ≤ (1 - ε) * ((3 - 4 * p) * u) + ε * (-u) := by
  linarith [mul_nonneg (mul_nonneg hp he) hu]

private theorem growth (u loss : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (pos : ∀ j, 0 ≤ u j) (cost : ∀ j, 0 ≤ loss j)
    (step : ∀ j, u (j+1) ≥ 3 * (1 - loss j) * u j - 2 * η)
    (j : ℕ) (small : ∑ i ∈ range j, loss i ≤ 1) :
    (3:ℝ)^j * ((1 - ∑ i ∈ range j, loss i) * u 0 - η) + η ≤ u j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ] at small ⊢
    have old : ∑ i ∈ range j, loss i ≤ 1 := by linarith [cost j]
    have nn : 0 ≤ ∑ i ∈ range j, loss i := sum_nonneg fun i _ => cost i
    have h := mul_le_mul_of_nonneg_left (ih old) (show 0 ≤ 3 * (1 - loss j) by linarith)
    have pow : 1 ≤ (3:ℝ)^j := one_le_pow₀ (by norm_num)
    have cross := mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ (3:ℝ)^j by positivity)
      (cost j)) nn) (pos 0)
    have offset := mul_nonneg (mul_nonneg (sub_nonneg.mpr pow) (cost j)) hη
    rw [pow_succ]
    linarith [step j]

/-- If the starting amplitude is large enough for K levels, the sum of
true hit probabilities over the tried lengths is bounded below. -/
theorem success (u b e : ℕ → ℝ) (K : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (pos : ∀ j, 0 ≤ u j) (unit : u K ≤ 1)
    (falsePos : ∀ j, 0 ≤ b j) (reflection : ∀ j, 0 ≤ e j)
    (step : ∀ j, u (j+1) ≥ (3 - 4 * (u j ^ 2 + b j + e j)) * u j - 2 * η)
    (noise : ∑ j ∈ range K, (b j + e j) ≤ 1/16)
    (start : 1 < (3:ℝ)^K * (u 0 / 2 - η)) : 1/16 ≤ ∑ j ∈ range K, u j ^ 2 := by
  by_contra! fail
  let loss (j : ℕ) := 4/3 * (u j ^ 2 + (b j + e j))
  have lp (j : ℕ) : 0 ≤ loss j := by
    have := falsePos j
    have := reflection j
    unfold loss
    positivity
  have ls : ∑ j ∈ range K, loss j ≤ 1/2 := by
    unfold loss
    rw [← mul_sum, sum_add_distrib]
    linarith
  have recStep (j : ℕ) : u (j+1) ≥ 3 * (1 - loss j) * u j - 2 * η := by
    unfold loss
    linarith [step j]
  have h := growth u loss hη pos lp recStep K (by linarith)
  have a := mul_le_mul_of_nonneg_left ls (show 0 ≤ (3:ℝ)^K * u 0 from
    mul_nonneg (by positivity) (pos 0))
  linarith

/-- The per-level linear overhead does not introduce a logarithmic factor. -/
theorem communication (C : ℕ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (step : ∀ j, C (j+1) ≤ 3 * C j + (j + 1 : ℝ) * a) (K : ℕ) :
    C K + (K + 1 : ℝ) * a ≤ (3:ℝ)^K * (C 0 + a) := by
  induction K with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ]
    linarith [step j, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha]

#print axioms compressed_gain
#print axioms success
#print axioms communication
end
end MissingWord
