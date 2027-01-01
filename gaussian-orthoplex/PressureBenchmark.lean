module

public import PressureGaussian

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GaussianOrthoplex

theorem standard_pdf_exp (x : ℝ) :
    gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 0 * Real.exp (0 * x - x ^ 2 / 2) := by
  simp [gaussianPDFReal, neg_div]

theorem standard_mass_integral {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Icc (-t) t) = ∫ x in (-t)..t, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1)),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (neg_le_self ht.le)]

theorem standard_mass_exp {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Icc (-t) t) = gaussianPDFReal 0 1 0 *
      ∫ x in (-t)..t, 1 * Real.exp (0 * x - x ^ 2 / 2) := by
  rw [standard_mass_integral ht, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simpa only [one_mul] using standard_pdf_exp x

theorem standard_mass_pos (t : ℝ) (ht : 0 < t) : 0 < (gaussianReal 0 1).real (Icc (-t) t) := by
  let _ := standard_real_open_pos
  have h := isOpen_Ioo.measure_pos (gaussianReal 0 1) (nonempty_Ioo.mpr (neg_lt_self ht))
  exact ENNReal.toReal_pos (h.trans_le (measure_mono Ioo_subset_Icc_self)).ne' (measure_ne_top _ _)

private theorem standard_pdf_continuous : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

private theorem standard_mass_half {t : ℝ} (ht : 0 < t) :
    (gaussianReal 0 1).real (Icc (-t) t) = 2 * ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x := by
  have hc := standard_pdf_continuous
  have hev (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal]
  have he : (∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x) =
      ∫ x in (-t)..0, gaussianPDFReal 0 1 x := by
    simpa only [hev, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := t) (gaussianPDFReal 0 1))
  rw [standard_mass_integral ht, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-t) 0) (hc.intervalIntegrable 0 t), ← he, two_mul]

theorem standard_mass_hasDerivAt (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => (gaussianReal 0 1).real (Icc (-s) s)) (2 * gaussianPDFReal 0 1 t) t := by
  have hc := standard_pdf_continuous
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  refine (hd.const_mul 2).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact standard_mass_half hs

end GaussianOrthoplex
