module

public import FacetShift

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter

namespace GaussianOrthoplex

theorem shiftedMass_substitution (t : ℝ) (g : ℝ → ℝ) {r : ℝ} (hr : 0 < 1 + r) :
    (∫ s, (Iic t).indicator g ((s - r * t) / (1 + r)) ∂gaussianReal 0 1) =
      shiftedMass t g r := by
  let h (s : ℝ) := gaussianPDFReal 0 1 ((1 + r) * s + r * t) * (Iic t).indicator g s
  calc
    _ = ∫ s, h ((1 + r)⁻¹ * (s - r * t)) := by
      rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have he : (1 + r) * ((1 + r)⁻¹ * (s - r * t)) + r * t = s := by
        rw [mul_inv_cancel_left₀ hr.ne', sub_add_cancel]
      simp only [h, he, div_eq_inv_mul, smul_eq_mul]
    _ = ∫ s, h ((1 + r)⁻¹ * s) :=
      integral_sub_right_eq_self (fun s => h ((1 + r)⁻¹ * s)) (r * t)
    _ = (1 + r) * ∫ s, h s := by
      rw [Measure.integral_comp_inv_mul_left, abs_of_pos hr, smul_eq_mul]
    _ = shiftedMass t g r := by
      rw [shiftedMass, ← integral_const_mul, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Iic t
      · simp only [h, Set.indicator_of_mem hs, ← shift_density t r s, shiftIntegrand]
        ring
      · simp only [h, Set.indicator_of_notMem hs, mul_zero]

end GaussianOrthoplex
