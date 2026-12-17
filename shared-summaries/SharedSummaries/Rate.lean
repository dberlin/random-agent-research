module

public import SharedSummaries.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Rational certificates for the decimal form of the AND-gate lower bound. -/
@[expose] public section
namespace SharedSummaries
open Real Finset

private theorem log_P_upper : Real.log P ≤ 0.281203 := by
  rw [Real.log_le_iff_le_exp P_pos]
  refine P_bounds.2.le.trans (le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8))
  norm_num [sum_range_succ, Nat.factorial]

private theorem sigma_upper : 1+σ^2 ≤ 1.96052 := by
  have hp := P_pos
  have hd := D_pos
  have he : 1+σ^2 = 2 - (Real.sqrt 2 - 1) / ((P+1)*(2*P^2+1)) := by
    rw [sigma_sq, div_pow, P_cubic]
    unfold D α
    field_simp
    ring
  rw [he, sub_le_comm, le_div_iff₀ (by positivity)]
  have h : 1.41421 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hP : P^2 ≤ 1.32472^2 := pow_le_pow_left₀ hp.le P_bounds.2.le _
  have hU := mul_le_mul (show P+1 ≤ 1.32472+1 by linarith [P_bounds.2])
    (show 2*P^2+1 ≤ 2*1.32472^2+1 by linarith) (by positivity) (by norm_num)
  linarith only [h, hU]

private theorem log_sigma_upper : Real.log (1+σ^2) ≤ 0.67321 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine sigma_upper.trans (le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 9))
  norm_num [sum_range_succ, Nat.factorial]

theorem rate_lower : 1.1942 ≤ 1+β/τ := by
  rw [← sub_le_iff_le_add', le_div_iff₀ tau_pos]
  unfold β τ Real.logb
  have h := Real.log_two_gt_d9
  have h2 : 0 < Real.log 2 := by linarith
  field_simp
  linarith only [h, log_P_upper, log_sigma_upper]

#print axioms rate_lower
end SharedSummaries
