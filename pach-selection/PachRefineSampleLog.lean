module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Filter Real

def depth (d : ℝ) := ⌈64*log d⌉₊

def logPrice (d : ℝ) := 2048*65^2*(log d)^4

lemma depth_bounds {d : ℝ} (hd : 4 ≤ d) (hx : 1 ≤ log d) :
    4*d^13 ≤ (2:ℝ)^depth d ∧ (depth d:ℝ) ≤ 65*log d := by
  have dp : 0 < d := by linarith
  have xp : 0 ≤ log d := by linarith
  have half : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h
    linarith only [h]
  constructor
  · rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,log_pow]
    push_cast
    have lo : 64*log d ≤ (depth d:ℝ) := Nat.le_ceil _
    linarith only [lo,hx,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) (depth d)),
      log_le_log (by norm_num) hd]
  unfold depth
  linarith only [hx,Nat.ceil_lt_add_one (show 0 ≤ 64*log d by positivity)]

lemma log_price_eventually {ξ : ℝ} (hξ : 0 < ξ) : ∀ᶠ d : ℝ in atTop, 4*logPrice d ≤ d^ξ := by
  have h := (isLittleO_log_rpow_rpow_atTop 4 hξ).bound (show 0 < (1:ℝ)/(4*2048*65^2) by norm_num)
  filter_upwards [h,eventually_gt_atTop 1] with d hd h₁
  have dp := zero_lt_one.trans h₁
  change ‖log d ^ (4:ℝ)‖ ≤ 1/(4*2048*65^2)*‖d^ξ‖ at hd
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hd
  unfold logPrice
  linarith only [hd]

lemma narrow_log_eventually {c : ℝ} (hc : 0 < c) : ∀ᶠ d : ℝ in atTop,
    4*d^(-2/5:ℝ) ≤ 1 ∧ 1/4 ≤ c*log (1/(4*d^(-2/5:ℝ))) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop (5*(log 4+1/(4*c))))] with d hd hx
  have dp := zero_lt_one.trans hd
  have le : 1/(4*c) ≤ log (1/(4*d^(-2/5:ℝ))) := by
    rw [one_div (4*d^(-2/5:ℝ)),log_inv,log_mul (by norm_num) (by positivity),log_rpow dp]
    linarith only [hx,log_nonneg (by norm_num : (1:ℝ) ≤ 4),show 0 ≤ 1/(4*c) by positivity]
  constructor
  · have one := (log_nonneg_iff (by positivity : 0 < 1/(4*d^(-2/5:ℝ)))).mp
      ((show 0 ≤ 1/(4*c) by positivity).trans le)
    exact (one_le_div (by positivity : 0 < 4*d^(-2/5:ℝ))).mp one
  calc
    _ = c*(1/(4*c)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left le hc.le

lemma large_radius {d : ℝ} (hd : 4 ≤ d) : 2 ≤ d^(-2/5:ℝ)*d := by
  have dp : 0 < d := by linarith
  rw [← rpow_add_one dp.ne']
  have lo : 2 ≤ d^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    exact le_sqrt_of_sq_le (by linarith only [hd])
  exact lo.trans (rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))

end PachSelection.Refine
