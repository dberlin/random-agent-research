module

public import CodePeak
public import FacetLaw

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

private theorem density_translation (a s : ℝ) :
    gaussianPDFReal 0 1 (s - a) = gaussianPDFReal 0 1 s * (Real.exp (-(a ^ 2) / 2) * Real.exp (a * s)) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

private theorem scalar_translation (f : ℝ → ℝ) (a : ℝ) :
    (∫ s, f (s + a) ∂gaussianReal 0 1) =
      ∫ s, Real.exp (-(a ^ 2) / 2) * (Real.exp (a * s) * f s) ∂gaussianReal 0 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  calc
    _ = ∫ s, gaussianPDFReal 0 1 (s - a) * f s := by
      rw [← integral_add_right_eq_self (fun s => gaussianPDFReal 0 1 (s - a) * f s) a]
      simp only [add_sub_cancel_right, smul_eq_mul]
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [density_translation, smul_eq_mul]
      ring

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Likelihood ratio of a translated ambient standard Gaussian, on an arbitrary measurable cell. -/
theorem code_cell_shift {v : E} (hv : ‖v‖ = 1) (a : ℝ) {A : Set E} (hA : MeasurableSet A) :
    (stdGaussian E).real {x | x + a • v ∈ A} =
      Real.exp (-(a ^ 2) / 2) * ∫ x, A.indicator (fun x => Real.exp (a * ⟪v, x⟫)) x ∂stdGaussian E := by
  let B := {x | x + a • v ∈ A}
  have hB : MeasurableSet B := hA.preimage (show Measurable (fun x : E => x + a • v) by fun_prop)
  let c := Real.exp (-(a ^ 2) / 2)
  have h₁ : Integrable (B.indicator (1 : E → ℝ)) (stdGaussian E) := (integrable_const _).indicator hB
  have h₂ := ((projection_exp_integrable hv a).indicator hA).const_mul c
  change (stdGaussian E).real B = c * _
  rw [← integral_indicator_one hB, ← integral_const_mul, slicePoint_integral hv h₁,
    slicePoint_integral hv h₂]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  calc
    _ = ∫ s, A.indicator (1 : E → ℝ) (slicePoint v x (s + a)) ∂gaussianReal 0 1 := by
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      have he : slicePoint v x (s + a) = slicePoint v x s + a • v := by
        rw [slicePoint, slicePoint, add_smul, add_assoc]
      change B.indicator (1 : E → ℝ) (slicePoint v x s) =
        A.indicator (1 : E → ℝ) (slicePoint v x (s + a))
      rw [he]
      simp [B, Set.indicator]
    _ = _ := by
      rw [scalar_translation (fun s => A.indicator (1 : E → ℝ) (slicePoint v x s)) a]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases h : slicePoint v x s ∈ A <;> simp [h, slicePoint_projection hv, c]

end GaussianOrthoplex
