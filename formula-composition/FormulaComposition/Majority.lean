module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace FormulaComposition

/-- Binomial-majority polynomial evaluated by conditioning on the first vote.
The score is two raised to the excess of positive votes. Ties favor +1. -/
noncomputable def majority (p : ℝ) : ℕ → ℝ → ℝ
  | 0, z => if 1 ≤ z then 1 else -1
  | r + 1, z => p * majority p r (2 * z) + (1 - p) * majority p r (z / 2)

private theorem majority_step {p a b t A B : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : |a - t| ≤ A) (hb : |b - t| ≤ B) :
    |p * a + (1 - p) * b - t| ≤ p * A + (1 - p) * B := by
  rw [show p * a + (1 - p) * b - t = p * (a - t) + (1 - p) * (b - t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp')]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hp)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp'))

/-- One-step exponential supermartingale bound, directly on the polynomial.
No external large-deviation estimate is needed. -/
theorem majority_positive {p : ℝ} (hp : 4 / 5 ≤ p) (hp' : p ≤ 1) (r : ℕ)
    {z : ℝ} (hz : 0 < z) : |majority p r z - 1| ≤ 2 * (4 / 5 : ℝ) ^ r / z := by
  induction r generalizing z with
  | zero =>
    rw [majority, pow_zero, mul_one, le_div_iff₀ hz]
    split
    · norm_num
    · next h => norm_num; linarith
  | succ r ih =>
    rw [majority]
    refine (majority_step (by linarith : 0 ≤ p) hp' (ih (z := 2 * z) (by positivity))
      (ih (z := z / 2) (by positivity))).trans ?_
    have h : p / 2 + (1 - p) * 2 ≤ 4 / 5 := by linarith
    calc
      _ = 2 * (4 / 5 : ℝ) ^ r / z * (p / 2 + (1 - p) * 2) := by ring
      _ ≤ 2 * (4 / 5 : ℝ) ^ r / z * (4 / 5) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [pow_succ]; ring

theorem majority_negative {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 5) (r : ℕ)
    {z : ℝ} (hz : 0 < z) : |majority p r z - (-1)| ≤ 2 * (4 / 5 : ℝ) ^ r * z := by
  induction r generalizing z with
  | zero =>
    rw [majority, pow_zero, mul_one]
    split
    · next h => norm_num; linarith
    · norm_num; positivity
  | succ r ih =>
    rw [majority]
    refine (majority_step hp (by linarith : p ≤ 1) (ih (z := 2 * z) (by positivity))
      (ih (z := z / 2) (by positivity))).trans ?_
    have h : p * 2 + (1 - p) / 2 ≤ 4 / 5 := by linarith
    calc
      _ = 2 * (4 / 5 : ℝ) ^ r * z * (p * 2 + (1 - p) / 2) := by ring
      _ ≤ 2 * (4 / 5 : ℝ) ^ r * z * (4 / 5) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Amplification of a signed approximant with error at most 1/4. -/
theorem majority_amplifies {a t : ℝ} (ht : t = 1 ∨ t = -1) (ha : |t - a| ≤ 1 / 4) (r : ℕ) :
    |t - majority ((1 + (4 / 5) * a) / 2) r 1| ≤ 2 * (4 / 5 : ℝ) ^ r := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp ha
  rw [abs_sub_comm]
  rcases ht with rfl | rfl
  · simpa only [div_one] using majority_positive (p := (1 + (4 / 5) * a) / 2)
      (by linarith) (by linarith) r (z := 1) (by norm_num)
  · simpa only [mul_one] using majority_negative (p := (1 + (4 / 5) * a) / 2)
      (by linarith) (by linarith) r (z := 1) (by norm_num)

end FormulaComposition
