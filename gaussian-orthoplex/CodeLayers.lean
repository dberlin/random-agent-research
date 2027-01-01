module

public import CodePeak
public import PressureCube

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

private theorem peak_tail (u : I → E) {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (stdGaussian E).real {x | r < Real.exp (a * codePeak u x)} =
      1 - (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ Real.log r / a} := by
  let B := {x | ∀ i, ⟪u i, x⟫ ≤ Real.log r / a}
  have he : {x | r < Real.exp (a * codePeak u x)} = Bᶜ := by
    ext x
    change r < Real.exp (a * codePeak u x) ↔ ¬∀ i, ⟪u i, x⟫ ≤ Real.log r / a
    rw [← codePeak_le_iff, le_div_iff₀ ha, mul_comm, Real.le_log_iff_exp_le hr, not_le]
  have hm : MeasurableSet B := by
    unfold B
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  rw [he, probReal_compl_eq_one_sub hm]

theorem codeMoment_layers {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {a : ℝ} (ha : 0 < a) :
    codeMoment u a = ∫ r in Ioi (0 : ℝ),
      1 - (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ Real.log r / a} := by
  rw [codeMoment, (codeExp_integrable hu a).integral_eq_integral_meas_lt
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr => peak_tail u ha hr

omit [NeZero d] in
theorem positive_layer_strict {f g : E → ℝ}
    (hf : Integrable f (stdGaussian E)) (hg : Integrable g (stdGaussian E))
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hle : ∀ r : ℝ, 0 < r → (stdGaussian E).real {x | r < f x} ≤ (stdGaussian E).real {x | r < g x})
    (hlt : ∀ r : ℝ, 1 < r → (stdGaussian E).real {x | r < f x} < (stdGaussian E).real {x | r < g x}) :
    (∫ x, f x ∂stdGaussian E) < ∫ x, g x ∂stdGaussian E := by
  let F (r : ℝ) := stdGaussian E {x | r < f x}
  let G (r : ℝ) := stdGaussian E {x | r < g x}
  have hfm := lintegral_eq_lintegral_meas_lt (stdGaussian E) (Eventually.of_forall hf0) hf.aemeasurable
  have hgm := lintegral_eq_lintegral_meas_lt (stdGaussian E) (Eventually.of_forall hg0) hg.aemeasurable
  have hfin : (∫⁻ r in Ioi 0, F r) ≠ ∞ := hfm.symm.trans_lt hf.lintegral_lt_top |>.ne
  have hmeas : Measurable G := Antitone.measurable fun _ _ h =>
    measure_mono fun _ hx => lt_of_le_of_lt h hx
  have hle' : F ≤ᵐ[volume.restrict (Ioi 0)] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (hle r hr)
  have hpos : (volume.restrict (Ioi (0 : ℝ))) (Ioi 1) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_self_of_subset_left
      (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
    exact isOpen_Ioi.measure_ne_zero volume nonempty_Ioi
  have hstrict := lintegral_strict_mono_of_ae_le_of_ae_lt_on hmeas.aemeasurable hfin hle' hpos
    (Eventually.of_forall fun r hr =>
      (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (hlt r hr))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg0) hg.aestronglyMeasurable]
  exact (ENNReal.toReal_lt_toReal hf.lintegral_lt_top.ne hg.lintegral_lt_top.ne).mpr
    (hfm.trans_lt (hstrict.trans_eq hgm.symm))

theorem unit_mass_nonpositive {t : ℝ} (ht : t ≤ 0) : (gaussianReal 0 1).real (Icc (-t) t) = 0 := by
  have hs : Icc (-t) t ⊆ ({0} : Set ℝ) := by
    intro x hx
    exact mem_singleton_iff.mpr (by linarith only [hx.1, hx.2, ht])
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  exact measure_mono_null hs (gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton 0))

theorem codeMoment_strict_of_cdf {u v : I → E} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hsv : IsSignedONB v) {a : ℝ} (ha : 0 < a)
    (h : ∀ t : ℝ, 0 < t → ((gaussianReal 0 1).real (Icc (-t) t)) ^ d <
      (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t}) : codeMoment u a < codeMoment v a := by
  refine positive_layer_strict (codeExp_integrable hu a) (codeExp_integrable hv a)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) ?_ ?_
  · intro r hr
    rw [peak_tail u ha hr, peak_tail v ha hr, signedONB_probability v hsv]
    apply sub_le_sub_left
    rcases lt_or_ge 0 (Real.log r / a) with ht | ht
    · exact (h _ ht).le
    rw [unit_mass_nonpositive ht, zero_pow (NeZero.ne d)]
    exact measureReal_nonneg
  · intro r hr
    have hr0 := zero_lt_one.trans hr
    rw [peak_tail u ha hr0, peak_tail v ha hr0, signedONB_probability v hsv]
    exact sub_lt_sub_left (h _ (div_pos (Real.log_pos hr) ha)) _

theorem codeMoment_signed_eq {u v : I → E} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (hsu : IsSignedONB u) (hsv : IsSignedONB v) {a : ℝ} (ha : 0 < a) :
    codeMoment u a = codeMoment v a := by
  rw [codeMoment_layers hu ha, codeMoment_layers hv ha]
  simp_rw [signedONB_probability u hsu, signedONB_probability v hsv]

end GaussianOrthoplex
