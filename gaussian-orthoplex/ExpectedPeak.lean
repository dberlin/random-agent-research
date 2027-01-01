module

public import CodeOptimum
public import FacetAssembly

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem codePeak_integrable {u : I → E} (hu : ∀ i, ‖u i‖ = 1) :
    Integrable (codePeak u) (stdGaussian E) := by
  have hn : Integrable (fun x : E => ‖x‖) (stdGaussian E) := IsGaussian.integrable_id.norm
  refine hn.mono' (codePeak_continuous u).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  obtain ⟨i, hi⟩ := codePeak_attained u x
  rw [← hi, Real.norm_eq_abs]
  simpa only [hu, one_mul] using abs_real_inner_le_norm (u i) x

theorem signed_peak_nonnegative {v : I → E} (hsv : IsSignedONB v) (x : E) : 0 ≤ codePeak v x := by
  obtain ⟨b, e, he⟩ := hsv
  have hp := le_codePeak v x (e (0, false))
  have hn := le_codePeak v x (e (0, true))
  simp only [he, Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hp hn
  linarith only [hp, hn]

private theorem clipped_peak_tail (u : I → E) {t : ℝ} (ht : 0 < t) :
    (stdGaussian E).real {x | t < max (codePeak u x) 0} =
      1 - (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} := by
  have he : {x | t < max (codePeak u x) 0} = {x | ∀ i, ⟪u i, x⟫ ≤ t}ᶜ := by
    ext x
    change t < max (codePeak u x) 0 ↔ ¬∀ i, ⟪u i, x⟫ ≤ t
    rw [← codePeak_le_iff, not_le, lt_max_iff, or_iff_left ht.le.not_gt]
  rw [he, probReal_compl_eq_one_sub (measurable_facets u (fun _ => t))]

theorem signed_peak_integral {v : I → E} (hsv : IsSignedONB v) :
    (∫ x, codePeak v x ∂stdGaussian E) = ∫ t in Ioi (0 : ℝ),
      1 - ((gaussianReal 0 1).real (Icc (-t) t)) ^ d := by
  rw [(codePeak_integrable (signedONB_unit hsv)).integral_eq_integral_meas_lt
    (Eventually.of_forall (signed_peak_nonnegative hsv))]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have he := clipped_peak_tail v ht
  simpa only [max_eq_left (signed_peak_nonnegative hsv _), signedONB_probability v hsv] using he

/-- Genuine expectations, including the possibly negative part of a nonsymmetric maximum. -/
theorem gaussian_expected_maximum {u v : I → E} (hu : ∀ i, ‖u i‖ = 1) (hsv : IsSignedONB v) :
    (∫ x, codePeak u x ∂stdGaussian E) ≤ (∫ x, codePeak v x ∂stdGaussian E) ∧
    ((∫ x, codePeak u x ∂stdGaussian E) = (∫ x, codePeak v x ∂stdGaussian E) ↔ IsSignedONB u) := by
  by_cases hsu : IsSignedONB u
  · have he := (signed_peak_integral hsu).trans (signed_peak_integral hsv).symm
    exact ⟨he.le, iff_of_true he hsu⟩
  have htail (t : ℝ) (ht : 0 < t) :
      (stdGaussian E).real {x | t < max (codePeak u x) 0} < (stdGaussian E).real {x | t < codePeak v x} := by
    have h := clipped_peak_tail v ht
    simp only [max_eq_left (signed_peak_nonnegative hsv _), signedONB_probability v hsv] at h
    rw [clipped_peak_tail u ht, h]
    obtain ⟨hle, heq⟩ := gaussian_orthoplex u hu t ht
    exact sub_lt_sub_left (lt_of_le_of_ne hle fun he => hsu (heq.mp he.symm)) _
  have hclip : Integrable (fun x => max (codePeak u x) 0) (stdGaussian E) :=
    (codePeak_integrable hu).sup (integrable_const 0)
  have hlt := positive_layer_strict hclip (codePeak_integrable (signedONB_unit hsv))
    (fun _ => le_max_right _ _) (signed_peak_nonnegative hsv)
    (fun t ht => (htail t ht).le) (fun t ht => htail t (zero_lt_one.trans ht))
  have hle := integral_mono (codePeak_integrable hu) hclip (fun _ => le_max_left _ _)
  exact ⟨hle.trans hlt.le, iff_of_false (hle.trans_lt hlt).ne hsu⟩

theorem gaussian_expected_maximum_sharp {u : I → E} (hu : ∀ i, ‖u i‖ = 1) :
    let B := ∫ t in Ioi (0 : ℝ), 1 - ((gaussianReal 0 1).real (Icc (-t) t)) ^ d
    (∫ x, codePeak u x ∂stdGaussian E) ≤ B ∧
    ((∫ x, codePeak u x ∂stdGaussian E) = B ↔ IsSignedONB u) := by
  obtain ⟨v, hsv⟩ := exists_signedONB d
  have h := gaussian_expected_maximum hu hsv
  rw [signed_peak_integral hsv] at h
  exact h

end GaussianOrthoplex
