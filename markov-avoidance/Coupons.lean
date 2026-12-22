import Mathlib

/-!
# One-sided extrapolation without a degree promise

`countPoly r d` counts length-r strings on n symbols using at most d symbols,
as a polynomial in n. Append an arbitrary letter to a string with fewer than d
symbols, or one of the d already present to a string using exactly d. The
recurrence alone suffices: the certificate needs no formula for Stirling numbers.
-/

namespace MarkovAvoidance

open Polynomial

noncomputable section

def countPoly : ℕ → ℕ → ℝ[X]
  | 0, _ => 1
  | _ + 1, 0 => 0
  | r + 1, d + 1 =>
    (X - C (d + 1 : ℝ)) * countPoly r d + C (d + 1 : ℝ) * countPoly r (d + 1)

/-- The degree is bounded by the guessed budget even on higher-repeat paths. -/
theorem countPoly_degree (r d : ℕ) : (countPoly r d).natDegree ≤ d := by
  induction r generalizing d with
  | zero => simp [countPoly]
  | succ r ih =>
    cases d with
    | zero => simp [countPoly]
    | succ d =>
      rw [countPoly]
      apply natDegree_add_le_of_degree_le
      · refine natDegree_mul_le.trans ?_
        have hd := natDegree_X_sub_C_le (d + 1 : ℝ)
        exact (Nat.add_le_add hd (ih d)).trans (by omega)
      · exact natDegree_mul_le.trans (by simpa using ih (d + 1))

/-- All integer grid values 0,...,d are exact. At larger n, exactness still
holds on every execution with at most d repeats. -/
theorem countPoly_exact (r d n : ℕ) (h : n ≤ d ∨ r ≤ d) :
    (countPoly r d).eval (n : ℝ) = (n : ℝ) ^ r := by
  induction r generalizing d with
  | zero => simp [countPoly]
  | succ r ih =>
    cases d with
    | zero =>
      have hn : n = 0 := by omega
      simp [countPoly, hn]
    | succ d =>
      rw [countPoly, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_mul,
        eval_C, ih (d + 1) (by omega), pow_succ]
      by_cases hn : n = d + 1
      · simp [hn, mul_comm]
      · rw [ih d (by omega)]
        ring

/-- No overestimate when extrapolating any monomial to an integer alphabet. -/
theorem countPoly_bounds (r d n : ℕ) :
    0 ≤ (countPoly r d).eval (n : ℝ) ∧ (countPoly r d).eval (n : ℝ) ≤ (n : ℝ) ^ r := by
  induction r generalizing d with
  | zero => simp [countPoly]
  | succ r ih =>
    cases d with
    | zero => simp [countPoly]
    | succ d =>
      by_cases hn : n ≤ d + 1
      · rw [countPoly_exact _ _ _ (.inl hn)]
        exact ⟨by positivity, le_rfl⟩
      have h : 0 ≤ (n : ℝ) - (d + 1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast le_of_not_ge hn)
      rw [countPoly, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_mul, eval_C]
      constructor
      · exact add_nonneg (mul_nonneg h (ih d).1) (mul_nonneg (by positivity) (ih (d + 1)).1)
      · refine (add_le_add (mul_le_mul_of_nonneg_left (ih d).2 h)
          (mul_le_mul_of_nonneg_left (ih (d + 1)).2 (by positivity))).trans ?_
        rw [pow_succ]
        exact le_of_eq (by ring)

/-- Normalize at the extrapolation point: the missing fraction on any path is
nonnegative and bounded by its repeat-tail indicator. -/
theorem coupon_loss (r d : ℕ) (hd : 0 < d) :
    let loss := 1 - (countPoly r d).eval ((2 * d : ℕ) : ℝ) / ((2 * d : ℕ) : ℝ) ^ r
    0 ≤ loss ∧ loss ≤ if r ≤ d then (0 : ℝ) else 1 := by
  have hp : 0 < ((2 * d : ℕ) : ℝ) ^ r := by positivity
  have hb := countPoly_bounds r d (2 * d)
  dsimp only
  constructor
  · exact sub_nonneg.mpr ((div_le_one hp).mpr hb.2)
  · split
    next h => rw [countPoly_exact _ _ _ (.inr h), div_self hp.ne', sub_self]
    next => exact sub_le_self _ (div_nonneg hb.1 hp.le)

end
end MarkovAvoidance
