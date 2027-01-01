module

public import TiltUniform
public import TiltRadius
public import TiltQuadratic

@[expose] public section
namespace GaussianOrthoplex
open Real

private theorem uniform_probe_nonneg (α m : ℝ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    0 ≤ ∫ x in (-a)..a, tiltProbe α m r (tiltAverage α (√(3 * r))) x := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp
  have he := integral_tiltProbe_mul a α m r (tiltAverage α (√(3 * r)))
    (show Continuous (fun _ : ℝ => (1 : ℝ)) from continuous_const)
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, integral_pow] at he
  rw [he]
  linarith only [tiltedUniform_tangent α m h, tilt_radius_correction α ha hr]

private theorem gaussian_probe_nonneg (α m : ℝ) {h r : ℝ} (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ 3 * tiltIntegral h α (fun x => x ^ 2) - 2 * m * tiltIntegral h α (fun x => x) +
      (m ^ 2 - 3 * r) * tiltIntegral h α (fun _ => 1) -
      tiltAverage α (√(3 * r)) * (3 * tiltIntegral h 0 (fun x => x ^ 2) -
        3 * r * tiltIntegral h 0 (fun _ => 1)) := by
  have hp := gaussian_of_symmetric_integral_nonneg
    (continuous_tiltProbe α m r (tiltAverage α (√(3 * r)))) hh
    (fun _ ha => uniform_probe_nonneg α m ha.1 hr)
  have he (x : ℝ) : exp (α * x) * tiltWeight 0 x = tiltWeight α x := by
    simp only [tiltWeight, ← exp_add, zero_mul]
    congr 1
    ring
  rw [integral_tiltProbe_mul h α m r _ (continuous_tiltWeight 0)] at hp
  simpa only [tiltIntegral, one_mul, he] using hp

private theorem normalize_probe {Z M V Z₀ V₀ d : ℝ} (hz : 0 < Z) (hz₀ : 0 < Z₀)
    (hp : 0 ≤ 3 * V - 2 * (M / Z) * M + ((M / Z) ^ 2 - 3 * (V₀ / Z₀)) * Z -
      d * (3 * V₀ - 3 * (V₀ / Z₀) * Z₀)) :
    V₀ / Z₀ + (M / Z) ^ 2 / 3 ≤ V / Z := by
  have h₀ : 3 * V₀ - 3 * (V₀ / Z₀) * Z₀ = 0 := by
    rw [mul_assoc, div_mul_cancel₀ V₀ hz₀.ne', sub_self]
  have h₁ : M / Z * Z = M := div_mul_cancel₀ M hz.ne'
  rw [h₀, mul_zero, sub_zero] at hp
  apply (le_div_iff₀ hz).mpr
  linarith only [hp, congrArg (fun x => M / Z * x) h₁]

/-- (6) for every real tilt, with the same truncation radius on both sides. -/
theorem tiltedGaussian_moment (α : ℝ) {h : ℝ} (hh : 0 < h) :
    tiltMean h 0 (fun x => x ^ 2) + (tiltMean h α (fun x => x)) ^ 2 / 3 ≤
      tiltMean h α (fun x => x ^ 2) := by
  exact normalize_probe (tiltIntegral_one_pos α hh) (tiltIntegral_one_pos 0 hh)
    (gaussian_probe_nonneg α (tiltMean h α (fun x => x)) hh.le (tiltMean_sq_nonneg 0 hh))

end GaussianOrthoplex
