module

public import TiltSymmetricTransfer

@[expose] public section
namespace GaussianOrthoplex
open Real Set

/-- Uniform average of the exponential tilt, continuously extended to radius zero. -/
noncomputable def tiltAverage (α a : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, cosh (α * (a * u))

theorem uniform_mass_average (α a : ℝ) :
    (∫ x in (-a)..a, exp (α * x)) = 2 * a * tiltAverage α a := by
  have hc : Continuous (fun x => exp (α * x)) := by fun_prop
  have hs := intervalIntegral.mul_integral_comp_mul_left (f := fun x => cosh (α * x))
    (a := 0) (b := 1) a
  rw [mul_zero, mul_one] at hs
  rw [integral_symmetric_pair hc, mul_assoc, tiltAverage, hs, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change exp (α * x) + exp (α * -x) = 2 * cosh (α * x)
  rw [cosh_eq, mul_neg]
  ring

theorem tiltAverage_mono (α : ℝ) : MonotoneOn (tiltAverage α) (Ici 0) := by
  intro a ha b hb hab
  have hc (r : ℝ) : Continuous (fun x => cosh (α * (r * x))) := by fun_prop
  refine intervalIntegral.integral_mono_on zero_le_one ((hc a).intervalIntegrable _ _)
    ((hc b).intervalIntegrable _ _) ?_
  intro x _
  apply cosh_le_cosh.mpr
  rw [abs_mul, abs_mul α (b * x), abs_mul a, abs_mul b, abs_of_nonneg (mem_Ici.mp ha),
    abs_of_nonneg (mem_Ici.mp hb)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (abs_nonneg x)) (abs_nonneg α)

/-- Center the radius comparison at `b² = 3r`; the two changes of sign coincide. -/
theorem tilt_radius_correction (α : ℝ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    tiltAverage α (√(3 * r)) * (2 * a * (a ^ 2 - 3 * r)) ≤
      (a ^ 2 - 3 * r) * (∫ x in (-a)..a, exp (α * x)) := by
  let b := √(3 * r)
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb2 : b ^ 2 = 3 * r := sq_sqrt (by positivity)
  have hp : 0 ≤ (a ^ 2 - 3 * r) * (tiltAverage α a - tiltAverage α b) := by
    rcases le_total b a with h | h
    · exact mul_nonneg (sub_nonneg.mpr (hb2 ▸ pow_le_pow_left₀ hb h 2))
        (sub_nonneg.mpr (tiltAverage_mono α hb ha h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((pow_le_pow_left₀ ha h 2).trans_eq hb2))
        (sub_nonpos.mpr (tiltAverage_mono α ha hb h))
  rw [uniform_mass_average]
  change tiltAverage α b * (2 * a * (a ^ 2 - 3 * r)) ≤ _
  linarith only [mul_nonneg ha hp]

end GaussianOrthoplex
