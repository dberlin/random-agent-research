module

public import CountProfile

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GaussianOrthoplex.Count

variable {u t : ℝ}

private theorem w_div_small (ht : 0 < t) (ht' : t ≤ 1) : w t / t ≤ 1 / 3 := by
  have h := (tiltMean_zero_sq_bounds ht).2
  rw [← one_sub_p ht] at h
  have hw : w t ≤ 1 - p t := mul_le_of_le_one_left (sub_nonneg.mpr (p_lt_one ht).le)
    (p_lt_one ht).le
  exact (div_le_iff₀ ht).mpr (by nlinarith only [hw, h, mul_le_mul_of_nonneg_left ht' ht.le])

private theorem w_div_large (ht : 1 < t) : w t / t ≤ 2 * gaussianPDFReal 0 1 t / q 1 := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hq : q 1 ≤ q t := measureReal_mono (Icc_subset_Icc (neg_le_neg ht.le) ht.le)
  have hq1 : 0 < q 1 := standard_mass_pos 1 zero_lt_one
  calc
    w t / t ≤ p t / t := by
      apply div_le_div_of_nonneg_right _ ht0.le
      exact mul_le_of_le_one_right (p_pos ht0).le (sub_le_self _ (p_pos ht0).le)
    _ = 2 * gaussianPDFReal 0 1 t / q t := by
      unfold p
      rw [mul_right_comm, mul_div_right_comm, mul_div_cancel_right₀ _ ht0.ne']
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg zero_le_two (gaussianPDFReal_nonneg 0 1 t)) hq1 hq

theorem w_div_integrable : IntegrableOn (fun t => w t / t) (Ioi 0) := by
  have hc : ContinuousOn (fun t => w t / t) (Ioi 0) := fun _ ht =>
    ((w_deriv ht).continuousAt.div continuousAt_id (ne_of_gt ht)).continuousWithinAt
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have h : IntegrableOn (fun _ : ℝ => (1 : ℝ) / 3) (Ioc 0 1) :=
      integrableOn_const measure_Ioc_lt_top.ne
    refine h.integrable.mono' ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (div_pos (w_pos ht.1) ht.1).le]
    exact w_div_small ht.1 ht.2
  · have h : Integrable (fun t => 2 * gaussianPDFReal 0 1 t / q 1) :=
      ((integrable_gaussianPDFReal 0 1).const_mul 2).div_const _
    have hc' := hc.mono (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
    refine (h.integrableOn (s := Ioi 1)).integrable.mono' (hc'.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 := zero_lt_one.trans (show 1 < t from ht)
    rw [Real.norm_of_nonneg (div_pos (w_pos ht0) ht0).le]
    exact w_div_large ht

theorem b_div_continuous (hu : -1 < u) : ContinuousOn (fun t => b u t / t) (Ioi 0) :=
  fun _ ht => ((b_deriv hu ht).continuousAt.div continuousAt_id (ne_of_gt ht)).continuousWithinAt

theorem b_div_integrable (hu : -1 < u) : IntegrableOn (fun t => b u t / t) (Ioi 0) := by
  refine (w_div_integrable.integrable.const_mul (2 * |u|)).mono'
    ((b_div_continuous hu).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (abs_b_le hu ht) ht.le

theorem J_continuous (hu : -1 < u) : ContinuousOn (J u) (Ici 0) :=
  (b_div_integrable hu).continuousOn_Ici_primitive_Ioi

theorem J_deriv (hu : -1 < u) (ht : 0 < t) : HasDerivAt (J u) (-(b u t / t)) t := by
  have hi := b_div_integrable hu
  have hc := b_div_continuous hu
  have hint : IntervalIntegrable (fun s => b u s / s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr (hi.mono_set Ioc_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_right hint
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (Ioi_mem_nhds ht))
  refine (hd.const_sub (J u 0)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (sub_eq_iff_eq_add'.mpr
    (intervalIntegral.integral_interval_add_Ioi hi (hi.mono_set (Ioi_subset_Ioi (le_of_lt hs)))).symm).symm

theorem J_tendsto (_hu : -1 < u) : Tendsto (J u) atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero (f := fun s => b u s / s) (μ := volume) tendsto_id

end GaussianOrthoplex.Count
