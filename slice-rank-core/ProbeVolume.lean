module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace SliceCore.Block
open Finset

/-- Telescope backwards; natural subtraction lets us run through the zero tail. -/
private theorem sum_steps (q m : ℕ) (f g : ℕ → ℝ) (pos : ∀ n, 0 ≤ g n)
    (step : ∀ i < q, g (m - (i + 1)) + f i ≤ g (m - i)) :
    ∑ i ∈ range q, f i ≤ g m := by
  suffices g (m - q) + ∑ i ∈ range q, f i ≤ g m by linarith only [this, pos (m - q)]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ]
    linarith only [ih (fun i hi => step i (Nat.lt_succ_of_lt hi)), step q (Nat.lt_succ_self _)]

/-- Squaring twice expresses the midpoint inequalities as polynomial comparisons. -/
private theorem sqrt_gap {a b c : ℝ} (hab : a ≤ b)
    (pos : 0 ≤ a ^ 2 + b ^ 2 - c ^ 2)
    (sq : 0 ≤ (a ^ 2 + b ^ 2 - c ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2) : c ≤ b - a := by
  have h : 2 * a * b ≤ a ^ 2 + b ^ 2 - c ^ 2 :=
    le_of_sq_le_sq (by linarith only [sq]) pos
  exact le_of_sq_le_sq (by linarith only [h]) (sub_nonneg.mpr hab)

private theorem step_five (x : ℝ) (hx : 0 ≤ x) :
    2 / 5 * (x ^ 2 * √x) + (x + 1 / 2) * √(x + 1 / 2) ≤
      2 / 5 * ((x + 1) ^ 2 * √(x + 1)) := by
  have h : 5 / 2 * (x + 1 / 2) * √(x + 1 / 2) ≤ (x + 1) ^ 2 * √(x + 1) - x ^ 2 * √x := by
    apply sqrt_gap
    · gcongr <;> linarith
    all_goals
      simp only [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (show 0 ≤ x + 1 by positivity),
        Real.sq_sqrt (show 0 ≤ x + 1 / 2 by positivity)]
      ring_nf
      positivity
  linarith only [h]

private theorem step_seven (x : ℝ) (hx : 0 ≤ x) :
    2 / 7 * (x ^ 3 * √x) + (x + 1 / 2) ^ 2 * √(x + 1 / 2) ≤
      2 / 7 * ((x + 1) ^ 3 * √(x + 1)) := by
  have h : 7 / 2 * (x + 1 / 2) ^ 2 * √(x + 1 / 2) ≤
      (x + 1) ^ 3 * √(x + 1) - x ^ 3 * √x := by
    apply sqrt_gap
    · gcongr <;> linarith
    all_goals
      simp only [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt (show 0 ≤ x + 1 by positivity),
        Real.sq_sqrt (show 0 ≤ x + 1 / 2 by positivity)]
      ring_nf
      positivity
  linarith only [h]

/-- Two midpoint sums for a general cubically bounded arm. -/
theorem cubic_arm_volume (c q : ℕ) (H : ℕ → ℕ → ℕ)
    (bound : ∀ i j, 27 * H i j ^ 2 ≤ c * (q + 1 - (i + 1) - (j + 1)) ^ 3) :
    ((∑ i ∈ range q, ∑ j ∈ range q, H i j : ℕ) : ℝ) ≤
      4 / 35 * √((c : ℝ) / 27) * (q : ℝ) ^ 3 * √q := by
  let m (i : ℕ) := q - (i + 1)
  have cell (i j : ℕ) : (H i j : ℝ) ≤
      √((c : ℝ) / 27) * ((m i - j : ℕ) * √(m i - j : ℕ)) := by
    have h : 27 * (H i j : ℝ) ^ 2 ≤ c * ((m i - j : ℕ) : ℝ) ^ 3 := by
      have b := bound i j
      rw [show q + 1 - (i + 1) - (j + 1) = m i - j by unfold m; omega] at b
      exact_mod_cast b
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    linarith only [h]
  let mid (n : ℕ) := ((n : ℝ) + 1 / 2) ^ 2 * √((n : ℝ) + 1 / 2)
  have row (i : ℕ) : ∑ j ∈ range q, (H i j : ℝ) ≤ √((c : ℝ) / 27) * (2 / 5 * mid (m i)) := by
    refine (sum_le_sum (fun j _ => cell i j)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply sum_steps q (m i) _ (fun n => 2 / 5 * mid n) (by intro n; unfold mid; positivity)
    intro j _
    by_cases hj : j < m i
    · rw [show m i - j = m i - (j + 1) + 1 by omega]
      unfold mid
      push_cast
      simpa only [show ∀ x : ℝ, x + 1 / 2 + 1 / 2 = x + 1 by intro x; ring,
        show ∀ x : ℝ, x + 1 / 2 + 1 = x + 1 + 1 / 2 by intro x; ring] using
        step_five ((m i - (j + 1) : ℕ) + (1 / 2 : ℝ)) (by positivity)
    · rw [Nat.sub_eq_zero_of_le (show m i ≤ j + 1 by omega),
        Nat.sub_eq_zero_of_le (not_lt.mp hj)]
      simp
  have outer : ∑ i ∈ range q, mid (m i) ≤ 2 / 7 * ((q : ℝ) ^ 3 * √q) := by
    apply sum_steps q q _ (fun n => 2 / 7 * ((n : ℝ) ^ 3 * √n)) (by intro n; positivity)
    intro i hi
    rw [show q - i = m i + 1 by unfold m; omega, Nat.cast_add, Nat.cast_one]
    exact step_seven (m i) (Nat.cast_nonneg _)
  push_cast
  refine (sum_le_sum (fun i _ => row i)).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left outer
    (by norm_num : (0 : ℝ) ≤ 2 / 5)) (Real.sqrt_nonneg ((c : ℝ) / 27))).trans_eq ?_
  ring

/-- The core and three arms, allowing different height functions on the arms. -/
theorem cubic_volume (c q : ℕ) (H : Fin 3 → ℕ → ℕ → ℕ)
    (bound : ∀ a i j, 27 * H a i j ^ 2 ≤ c * (q + 1 - (i + 1) - (j + 1)) ^ 3) :
    ((Nat.choose (2 * q + 1) 3 + ∑ a, ∑ i ∈ range q, ∑ j ∈ range q, H a i j : ℕ) : ℝ) ≤
      Nat.choose (2 * q + 1) 3 + 12 / 35 * √((c : ℝ) / 27) * (q : ℝ) ^ 3 * √q := by
  rw [Nat.cast_add, Nat.cast_sum]
  apply add_le_add_right
  refine (sum_le_sum (fun a _ => cubic_arm_volume c q (H a) (bound a))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

#check cubic_arm_volume
#print axioms cubic_arm_volume
#check cubic_volume
#print axioms cubic_volume
end SliceCore.Block
