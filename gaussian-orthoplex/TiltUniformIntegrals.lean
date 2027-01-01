module

public import Mathlib

@[expose] public section
namespace GaussianOrthoplex
open Real

/-- Scaled mass; no nonzero-tilt hypothesis is needed. -/
theorem uniform_mass_scaled (a α : ℝ) :
    α * (∫ x in (-a)..a, exp (α * x)) = 2 * sinh (α * a) := by
  rw [← intervalIntegral.integral_const_mul]
  have hd (x : ℝ) : HasDerivAt (fun z => exp (α * z)) (α * exp (α * x)) x :=
    ((hasDerivAt_id' x).const_mul α).exp.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => α * exp (α * x)) by fun_prop).intervalIntegrable _ _),
    sinh_eq, mul_neg]
  ring

theorem uniform_first_scaled (a α : ℝ) :
    α ^ 2 * (∫ x in (-a)..a, x * exp (α * x)) =
      2 * (α * a * cosh (α * a) - sinh (α * a)) := by
  rw [← intervalIntegral.integral_const_mul]
  have hd (x : ℝ) : HasDerivAt (fun z => (α * z - 1) * exp (α * z))
      (α ^ 2 * (x * exp (α * x))) x := by
    have d := (hasDerivAt_id' x).const_mul α
    exact ((d.sub_const 1).fun_mul d.exp).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => α ^ 2 * (x * exp (α * x))) by fun_prop).intervalIntegrable _ _),
    cosh_eq, sinh_eq, mul_neg]
  ring

theorem uniform_second_scaled (a α : ℝ) :
    α ^ 3 * (∫ x in (-a)..a, x ^ 2 * exp (α * x)) =
      2 * (((α * a) ^ 2 + 2) * sinh (α * a) - 2 * (α * a) * cosh (α * a)) := by
  rw [← intervalIntegral.integral_const_mul]
  have hd (x : ℝ) : HasDerivAt (fun z => ((α * z) ^ 2 - 2 * (α * z) + 2) * exp (α * z))
      (α ^ 3 * (x ^ 2 * exp (α * x))) x := by
    have d := (hasDerivAt_id' x).const_mul α
    exact ((((d.fun_pow 2).fun_sub (d.const_mul 2)).add_const 2).fun_mul d.exp).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x => α ^ 3 * (x ^ 2 * exp (α * x))) by fun_prop).intervalIntegrable _ _),
    cosh_eq, sinh_eq, mul_neg]
  ring

end GaussianOrthoplex
