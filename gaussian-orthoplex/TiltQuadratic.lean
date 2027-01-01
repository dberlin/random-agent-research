module

public import Mathlib

@[expose] public section
namespace GaussianOrthoplex
open Real

/-- Integral of an arbitrary quadratic in terms of three unnormalized moments. -/
theorem integral_quadratic_mul (a p q r : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ x in (-a)..a, (p * x ^ 2 - q * x + r) * w x) =
      p * (∫ x in (-a)..a, x ^ 2 * w x) - q * (∫ x in (-a)..a, x * w x) +
        r * (∫ x in (-a)..a, w x) := by
  have hv : Continuous (fun x => p * (x ^ 2 * w x)) := by fun_prop
  have hm : Continuous (fun x => q * (x * w x)) := by fun_prop
  have hz : Continuous (fun x => r * w x) := by fun_prop
  calc
    _ = ∫ x in (-a)..a, p * (x ^ 2 * w x) - q * (x * w x) + r * w x := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((hv.fun_sub hm).intervalIntegrable _ _)
        (hz.intervalIntegrable _ _), intervalIntegral.integral_sub (hv.intervalIntegrable _ _)
        (hm.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Tangent in the first moment, corrected by an untilted centered quadratic. -/
noncomputable def tiltProbe (α m r d x : ℝ) : ℝ :=
  (3 * x ^ 2 - 2 * m * x + (m ^ 2 - 3 * r)) * exp (α * x) - d * (3 * x ^ 2 - 3 * r)

theorem continuous_tiltProbe (α m r d : ℝ) : Continuous (tiltProbe α m r d) := by
  unfold tiltProbe
  fun_prop

theorem integral_tiltProbe_mul (a α m r d : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ x in (-a)..a, tiltProbe α m r d x * w x) =
      3 * (∫ x in (-a)..a, x ^ 2 * (exp (α * x) * w x)) -
      2 * m * (∫ x in (-a)..a, x * (exp (α * x) * w x)) +
      (m ^ 2 - 3 * r) * (∫ x in (-a)..a, exp (α * x) * w x) -
      d * (3 * (∫ x in (-a)..a, x ^ 2 * w x) - 3 * r * (∫ x in (-a)..a, w x)) := by
  have he : Continuous (fun x => exp (α * x) * w x) := by fun_prop
  have hc : Continuous (fun x => (3 * x ^ 2 - 2 * m * x + (m ^ 2 - 3 * r)) *
      (exp (α * x) * w x)) := by fun_prop
  have hd : Continuous (fun x => d * ((3 * x ^ 2 - 0 * x + -(3 * r)) * w x)) := by fun_prop
  calc
    _ = ∫ x in (-a)..a, (3 * x ^ 2 - 2 * m * x + (m ^ 2 - 3 * r)) *
        (exp (α * x) * w x) - d * ((3 * x ^ 2 - 0 * x + -(3 * r)) * w x) := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only [tiltProbe]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hd.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul d, integral_quadratic_mul a 3 (2 * m) (m ^ 2 - 3 * r) he,
        integral_quadratic_mul a 3 0 (-(3 * r)) hw]
      ring

end GaussianOrthoplex
