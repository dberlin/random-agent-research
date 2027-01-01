module

public import CodeDensity

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem signed_exponential_moment {v : I → E} (hsv : IsSignedONB v) (a : ℝ) :
    codeMoment v a = ∫ x in Ioi (0 : ℝ), signedPeakDensity d x * Real.exp (a * x) := by
  let f (x : ℝ) := Real.exp (a * x)
  have hf : Continuous f := by unfold f; fun_prop
  have hm : Measurable (fun x => ENNReal.ofReal (signedPeakDensity d x)) :=
    (signedPeakDensity_continuous d).measurable.ennreal_ofReal
  have he : (∫ x, f x ∂(stdGaussian E).map (codePeak v)) = codeMoment v a :=
    integral_map (codePeak_continuous v).measurable.aemeasurable hf.aestronglyMeasurable
  rw [← he, signed_peak_law hsv, integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [ENNReal.toReal_ofReal (signedPeakDensity_nonneg d hx), smul_eq_mul, f]

private theorem translated_pdf_bridge (a x : ℝ) :
    gaussianPDFReal 0 1 (x - a) = gaussianPDFReal 0 1 x * (Real.exp (-(a ^ 2) / 2) * Real.exp (a * x)) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- Density form of the optimal success probability at normalized amplitude `a`. -/
theorem biorthogonalProbability_integral (d : ℕ) [NeZero d] {a : ℝ} (ha : 0 < a) :
    biorthogonalProbability d a = ∫ x in Ioi (0 : ℝ),
      gaussianPDFReal 0 1 (x - a) * ((gaussianReal 0 1).real (Icc (-x) x)) ^ (d - 1) := by
  obtain ⟨v, hsv⟩ := exists_signedONB d
  rw [← signedONB_decoding hsv ha, bestDecoding_eq (signedONB_unit hsv) ha,
    signed_exponential_moment hsv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [signedPeakDensity, centralPrimitive_pos_eq hx, translated_pdf_bridge]
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [div_mul_eq_mul_div, div_eq_iff (mul_pos zero_lt_two hd).ne']
  ring

theorem coding_integral_sharp {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {a : ℝ} (ha : 0 < a) :
    let B := ∫ x in Ioi (0 : ℝ),
      gaussianPDFReal 0 1 (x - a) * ((gaussianReal 0 1).real (Icc (-x) x)) ^ (d - 1)
    bestDecoding u a = (Real.exp (-(a ^ 2) / 2) / (2 * d)) * codeMoment u a ∧
    bestDecoding u a ≤ B ∧ (bestDecoding u a = B ↔ IsSignedONB u) := by
  obtain ⟨v, hsv⟩ := exists_signedONB d
  have h := biorthogonal_code_optimal hu hsv ha
  rw [signedONB_decoding hsv ha, biorthogonalProbability_integral d ha] at h
  exact ⟨bestDecoding_eq hu ha, h⟩

end GaussianOrthoplex
