module

public import FacetSection

@[expose] public section
open MeasureTheory ProbabilityTheory Complex
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem residual_norm_sq {v : E} (hv : ‖v‖ = 1) (w : E) :
    ‖w - ⟪w, v⟫ • v‖ ^ 2 = ‖w‖ ^ 2 - ⟪w, v⟫ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs]
  ring

/-- Refreshing one standard projection leaves the ambient law unchanged. -/
theorem slicePoint_map {v : E} (hv : ‖v‖ = 1) :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (fun z => slicePoint v z.1 z.2) =
      stdGaussian E := by
  apply Measure.ext_of_charFun
  funext w
  let y := w - ⟪w, v⟫ • v
  have hc : Continuous (fun z : E × ℝ => slicePoint v z.1 z.2) := by
    unfold slicePoint
    fun_prop
  have he (z : E × ℝ) : exp (⟪slicePoint v z.1 z.2, w⟫ * I) =
      exp (⟪z.1, y⟫ * I) * exp (⟪w, v⟫ * z.2 * I) := by
    rw [real_inner_comm, slicePoint_inner, real_inner_comm z.1 y, mul_comm z.2,
      ofReal_add, ofReal_mul, add_mul, exp_add]
  rw [charFun_apply, integral_map hc.measurable.aemeasurable (by fun_prop)]
  simp_rw [he]
  rw [integral_prod_mul (fun x : E => exp (⟪x, y⟫ * I)) (fun s : ℝ => exp (⟪w, v⟫ * s * I)),
    ← charFun_apply, ← charFun_apply_real, charFun_stdGaussian, charFun_gaussianReal,
    charFun_stdGaussian, ← exp_add]
  unfold y
  rw [← ofReal_pow, residual_norm_sq hv, ofReal_sub, ofReal_pow, ofReal_pow]
  congr 1
  norm_num
  ring

theorem slicePoint_integral {v : E} (hv : ‖v‖ = 1) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) :
    (∫ x, f x ∂stdGaussian E) = ∫ x, ∫ s, f (slicePoint v x s) ∂gaussianReal 0 1 ∂stdGaussian E := by
  let g := fun z : E × ℝ => slicePoint v z.1 z.2
  have hg : Measurable g := by unfold g slicePoint; fun_prop
  have hh : Integrable f (((stdGaussian E).prod (gaussianReal 0 1)).map g) := by
    rw [show ((stdGaussian E).prod (gaussianReal 0 1)).map g = stdGaussian E from slicePoint_map hv]
    exact hf
  have he := integral_map hg.aemeasurable hh.aestronglyMeasurable
  rw [show ((stdGaussian E).prod (gaussianReal 0 1)).map g = stdGaussian E from slicePoint_map hv] at he
  exact he.trans (integral_prod _ (hh.comp_measurable hg))

end GaussianOrthoplex
