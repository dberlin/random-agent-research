module

public import TiltHyperbolic
public import TiltUniformIntegrals

@[expose] public section
namespace GaussianOrthoplex
open Real

private theorem tilt_gap_nonneg (w : ℝ) :
    0 ≤ 3 * (2 * ((w ^ 2 + 2) * sinh w - 2 * w * cosh w)) * (2 * sinh w) -
      (w ^ 2 * (2 * sinh w) ^ 2 + (2 * (w * cosh w - sinh w)) ^ 2) := by
  calc
    0 ≤ 4 * ((w ^ 2 + 5) * sinh w ^ 2 - w ^ 2 - 4 * w * sinh w * cosh w) :=
      mul_nonneg (by norm_num) (tilt_hyperbolic_nonneg w)
    _ = _ := by linear_combination 4 * w ^ 2 * cosh_sq_sub_sinh_sq w

/-- Cross-multiplied form of (6) for a tilted uniform law, including zero tilt. -/
theorem tiltedUniform_moment (a α : ℝ) :
    a ^ 2 * (∫ x in (-a)..a, exp (α * x)) ^ 2 + (∫ x in (-a)..a, x * exp (α * x)) ^ 2 ≤
      3 * (∫ x in (-a)..a, x ^ 2 * exp (α * x)) * (∫ x in (-a)..a, exp (α * x)) := by
  by_cases hα : α = 0
  · subst α
    simp only [zero_mul, exp_zero, mul_one, intervalIntegral.integral_const, smul_eq_mul,
      integral_id, integral_pow]
    exact le_of_eq (by ring)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (pow_pos (sq_pos_of_ne_zero hα) 2)
  calc
    0 ≤ 3 * (α ^ 3 * (∫ x in (-a)..a, x ^ 2 * exp (α * x))) *
          (α * (∫ x in (-a)..a, exp (α * x))) -
        ((α * a) ^ 2 * (α * (∫ x in (-a)..a, exp (α * x))) ^ 2 +
          (α ^ 2 * (∫ x in (-a)..a, x * exp (α * x))) ^ 2) := by
      rw [uniform_second_scaled, uniform_first_scaled, uniform_mass_scaled]
      exact tilt_gap_nonneg (α * a)
    _ = _ := by ring

theorem uniform_mass_pos (α : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < ∫ x in (-a)..a, exp (α * x) :=
  intervalIntegral.integral_pos (by linarith) (by fun_prop)
    (fun _ _ => (exp_pos _).le) ⟨a, ⟨by linarith, le_rfl⟩, exp_pos _⟩

private theorem uniform_normalize {a Z M V : ℝ} (hZ : 0 < Z)
    (h : a ^ 2 * Z ^ 2 + M ^ 2 ≤ 3 * V * Z) :
    a ^ 2 / 3 + (M / Z) ^ 2 / 3 ≤ V / Z := by
  field_simp
  linarith only [h]

/-- Normalized moment inequality for a tilted uniform law on a nondegenerate interval. -/
theorem tiltedUniform_normalized (α : ℝ) {a : ℝ} (ha : 0 < a) :
    a ^ 2 / 3 +
      ((∫ x in (-a)..a, x * exp (α * x)) / (∫ x in (-a)..a, exp (α * x))) ^ 2 / 3 ≤
      (∫ x in (-a)..a, x ^ 2 * exp (α * x)) / (∫ x in (-a)..a, exp (α * x)) :=
  uniform_normalize (uniform_mass_pos α ha) (tiltedUniform_moment a α)

private theorem uniform_tangent_algebra {a Z M V : ℝ} (m : ℝ) (hZ : 0 < Z)
    (h : a ^ 2 * Z ^ 2 + M ^ 2 ≤ 3 * V * Z) :
    a ^ 2 * Z ≤ 3 * V - 2 * m * M + m ^ 2 * Z := by
  apply (mul_le_mul_iff_left₀ hZ).mp
  linarith only [h, sq_nonneg (M - m * Z)]

/-- The affine lower bounds for the squared mean can be averaged across radii. -/
theorem tiltedUniform_tangent (α m : ℝ) {a : ℝ} (ha : 0 < a) :
    a ^ 2 * (∫ x in (-a)..a, exp (α * x)) ≤
      3 * (∫ x in (-a)..a, x ^ 2 * exp (α * x)) -
      2 * m * (∫ x in (-a)..a, x * exp (α * x)) + m ^ 2 * (∫ x in (-a)..a, exp (α * x)) := by
  exact uniform_tangent_algebra m (uniform_mass_pos α ha) (tiltedUniform_moment a α)

end GaussianOrthoplex
