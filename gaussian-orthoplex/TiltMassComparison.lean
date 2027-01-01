module

public import TiltSymmetricTransfer

@[expose] public section
namespace GaussianOrthoplex
open Real

private theorem tilt_pair_mass (α x : ℝ) :
    tiltWeight 0 x + tiltWeight 0 (-x) ≤ tiltWeight α x + tiltWeight α (-x) := by
  have he : 2 ≤ exp (α * x) + exp (-(α * x)) := by
    linarith only [add_one_le_exp (α * x), add_one_le_exp (-(α * x))]
  unfold tiltWeight
  simp only [neg_sq, zero_mul, mul_neg, neg_zero, sub_eq_add_neg, zero_add, exp_add]
  linarith only [mul_le_mul_of_nonneg_right he (exp_pos (-(x ^ 2 / 2))).le]

theorem tilt_mass_minimal (α : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    tiltIntegral h 0 (fun _ => 1) ≤ tiltIntegral h α (fun _ => 1) := by
  have hc (a : ℝ) : Continuous (fun x => tiltWeight a x + tiltWeight a (-x)) := by
    unfold tiltWeight
    fun_prop
  simp only [tiltIntegral, one_mul]
  rw [integral_symmetric_pair (continuous_tiltWeight 0),
    integral_symmetric_pair (continuous_tiltWeight α)]
  exact intervalIntegral.integral_mono_on hh ((hc 0).intervalIntegrable _ _)
    ((hc α).intervalIntegrable _ _) (fun x _ => tilt_pair_mass α x)

private theorem tilt_mass_rescale (h : ℝ) :
    tiltIntegral h 0 (fun _ => 1) = h * ∫ x in (-1 : ℝ)..1, tiltWeight 0 (h * x) := by
  have he := intervalIntegral.mul_integral_comp_mul_left (f := tiltWeight 0)
    (a := -1) (b := 1) h
  simpa only [tiltIntegral, one_mul, mul_neg_one, mul_one] using he.symm

/-- Comparing the density on two dilates of the unit interval gives the mass-ratio bound. -/
theorem tilt_mass_scale_le {h t : ℝ} (hh : 0 ≤ h) (ht : h ≤ t) :
    h * tiltIntegral t 0 (fun _ => 1) ≤ t * tiltIntegral h 0 (fun _ => 1) := by
  have hc (s : ℝ) : Continuous (fun x => tiltWeight 0 (s * x)) := by
    unfold tiltWeight
    fun_prop
  have he (x : ℝ) : tiltWeight 0 (t * x) ≤ tiltWeight 0 (h * x) := by
    unfold tiltWeight
    apply exp_le_exp.mpr
    rw [zero_mul, zero_mul, mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh ht 2) (sq_nonneg x)]
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show (-1 : ℝ) ≤ 1 by norm_num)
    ((hc t).intervalIntegrable _ _) ((hc h).intervalIntegrable _ _) (fun x _ => he x)
  rw [tilt_mass_rescale t, tilt_mass_rescale h, ← mul_assoc, ← mul_assoc, mul_comm t h]
  exact mul_le_mul_of_nonneg_left hi (mul_nonneg hh (hh.trans ht))

end GaussianOrthoplex
