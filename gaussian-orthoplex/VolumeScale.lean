module

public import VolumeDensity

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Pointwise ENNReal

namespace GaussianOrthoplex

theorem interval_gaussian_lower {t : ℝ} (ht : 0 < t) :
    2 * t * gaussianPDFReal 0 1 t ≤ (gaussianReal 0 1).real (Icc (-t) t) := by
  have hi : IntegrableOn (gaussianPDFReal 0 1) (Icc (-t) t) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ = ∫ _x in Icc (-t) t, gaussianPDFReal 0 1 t := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (neg_lt_self ht).le]
      ring
    _ ≤ _ := by
      refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) hi
        measurableSet_Icc fun x hx => ?_
      simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem volume_scaled (K : Set E) {s : ℝ} (hs : 0 < s) :
    volume (s • K) = ENNReal.ofReal (s ^ d) * volume K := by
  rw [Measure.addHaar_smul_of_nonneg volume hs.le, finrank_euclideanSpace_fin]

theorem scaled_gaussian_bound {K : Set E} (hK : MeasurableSet K) (hfin : volume K ≠ ∞)
    {s : ℝ} (hs : 0 < s) :
    (stdGaussian E).real (s • K) ≤ gaussianPDFReal 0 1 0 ^ d * (s ^ d * volume.real K) := by
  have hf : volume (s • K) ≠ ∞ := by
    rw [volume_scaled K hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have h := stdGaussian_real_le_volume (hK.const_smul_of_ne_zero hs.ne') hf
  simpa only [measureReal_def, volume_scaled K hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs.le d)] using h

/-- Small-scale consequence of a Gaussian comparison. Infinite volume is allowed. -/
theorem volume_of_gaussian_dilates {K : Set E} (hK : MeasurableSet K) {t : ℝ} (ht : 0 < t)
    (h : ∀ s : ℝ, 0 < s → ((gaussianReal 0 1).real (Icc (-(s * t)) (s * t))) ^ d ≤
      (stdGaussian E).real (s • K)) : ENNReal.ofReal ((2 * t) ^ d) ≤ volume K := by
  by_cases hfin : volume K = ∞
  · rw [hfin]; exact le_top
  have haux (s : ℝ) (hs : 0 < s) :
      (2 * t * gaussianPDFReal 0 1 (s * t)) ^ d ≤ gaussianPDFReal 0 1 0 ^ d * volume.real K := by
    have ht' := mul_pos hs ht
    have hl := pow_le_pow_left₀ (mul_nonneg (mul_nonneg zero_le_two ht'.le)
      (gaussianPDFReal_nonneg 0 1 (s * t))) (interval_gaussian_lower ht') d
    apply (mul_le_mul_iff_right₀ (pow_pos hs d)).mp
    rw [← mul_pow, show s * (2 * t * gaussianPDFReal 0 1 (s * t)) =
      2 * (s * t) * gaussianPDFReal 0 1 (s * t) by ring,
      mul_left_comm (s ^ d) (gaussianPDFReal 0 1 0 ^ d)]
    exact (hl.trans (h s hs)).trans (scaled_gaussian_bound hK hfin hs)
  have hc : Continuous (fun s : ℝ => (2 * t * gaussianPDFReal 0 1 (s * t)) ^ d) := by
    unfold gaussianPDFReal
    fun_prop
  have hlim : (2 * t * gaussianPDFReal 0 1 (0 * t)) ^ d ≤ gaussianPDFReal 0 1 0 ^ d * volume.real K :=
    le_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (eventually_mem_nhdsWithin.mono haux)
  rw [zero_mul, mul_pow, mul_comm ((2 * t) ^ d)] at hlim
  have hp := pow_pos (gaussianPDFReal_pos 0 1 0 one_ne_zero) d
  have hvol : (2 * t) ^ d ≤ volume.real K := (mul_le_mul_iff_right₀ hp).mp hlim
  exact (ENNReal.ofReal_le_ofReal hvol).trans_eq (ENNReal.ofReal_toReal hfin)

end GaussianOrthoplex
