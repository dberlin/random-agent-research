module

public import Mathlib

@[expose] public section
open Real
namespace GaussianOrthoplex.Uniform
noncomputable section

def weight (l x : ℝ) := exp (l * (x - 1))

def mass (b l : ℝ) := ∫ x in b..(1 : ℝ), weight l x

def cost (b l : ℝ) := ∫ x in b..(1 : ℝ), x * (x + 1) * weight l x

theorem continuous_weight (l : ℝ) : Continuous (weight l) := by unfold weight; fun_prop

theorem continuous_mass : Continuous (fun p : ℝ × ℝ => mass p.1 p.2) := by
  unfold mass weight
  simp_rw [intervalIntegral.integral_symm 1]
  fun_prop

private theorem weight_deriv (l x : ℝ) : HasDerivAt (weight l) (l * weight l x) x := by
  unfold weight
  exact (((hasDerivAt_id' x).sub_const 1).const_mul l).exp.congr_deriv (by ring)

theorem mass_scaled (b l : ℝ) : l * mass b l = 1 - exp (l * (b - 1)) := by
  have hc : Continuous (fun x => l * weight l x) := by unfold weight; fun_prop
  rw [mass, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => weight_deriv l x) (hc.intervalIntegrable _ _)]
  simp [weight]

private theorem cost_deriv (l x : ℝ) :
    HasDerivAt (fun y => (l ^ 2 * y * (y + 1) - l * (2 * y + 1) + 2) * weight l y)
      (l ^ 3 * (x * (x + 1) * weight l x)) x := by
  have h := hasDerivAt_id' x
  have hd := ((h.const_mul (l ^ 2)).fun_mul (h.add_const 1)).fun_sub
    (((h.const_mul 2).add_const 1).const_mul l)
  exact ((hd.add_const 2).fun_mul (weight_deriv l x)).congr_deriv (by ring)

theorem cost_scaled (b l : ℝ) : l ^ 3 * cost b l = 2 * l ^ 2 - 3 * l + 2 -
    (l ^ 2 * b * (b + 1) - l * (2 * b + 1) + 2) * exp (l * (b - 1)) := by
  have hc : Continuous (fun x => l ^ 3 * (x * (x + 1) * weight l x)) := by
    unfold weight
    fun_prop
  rw [cost, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => cost_deriv l x) (hc.intervalIntegrable _ _)]
  simp only [weight, sub_self, mul_zero, exp_zero]
  ring

theorem cost_untilted (b : ℝ) :
    6 * cost b 0 - 4 * mass b 0 + mass b 0 ^ 2 = 2 * (1 - b) * ((1 - b) - 2) ^ 2 := by
  have hc : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
  simp only [cost, mass, weight, zero_mul, exp_zero, mul_one, intervalIntegral.integral_const,
    smul_eq_mul, show (fun x : ℝ => x * (x + 1)) = (fun x => x ^ 2 + x) by funext x; ring]
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (continuous_id'.intervalIntegrable _ _),
    integral_pow, integral_id]
  ring

end
end GaussianOrthoplex.Uniform
