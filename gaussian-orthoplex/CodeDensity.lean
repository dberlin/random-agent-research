module

public import CodeBenchmark
public import PressureBenchmark

@[expose] public section
open ProbabilityTheory MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace GaussianOrthoplex

/-- Odd extension of the central mass to the whole line, to differentiate through zero. -/
noncomputable def centralPrimitive (t : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x

private theorem pdf_continuous_bridge : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

theorem centralPrimitive_pos_eq {t : ℝ} (ht : 0 < t) :
    centralPrimitive t = (gaussianReal 0 1).real (Icc (-t) t) := by
  have hc := pdf_continuous_bridge
  have hev (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal]
  have he : (∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x) =
      ∫ x in (-t)..0, gaussianPDFReal 0 1 x := by
    simpa only [hev, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := t) (gaussianPDFReal 0 1))
  rw [centralPrimitive, standard_mass_integral ht, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-t) 0) (hc.intervalIntegrable 0 t), ← he, two_mul]

theorem centralPrimitive_deriv (t : ℝ) :
    HasDerivAt centralPrimitive (2 * gaussianPDFReal 0 1 t) t := by
  have hc := pdf_continuous_bridge
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_mul 2

noncomputable def signedPeakDensity (d : ℕ) (x : ℝ) : ℝ :=
  d * centralPrimitive x ^ (d - 1) * (2 * gaussianPDFReal 0 1 x)

theorem signedPeakDensity_continuous (d : ℕ) : Continuous (signedPeakDensity d) := by
  have hc : Continuous centralPrimitive := continuous_iff_continuousAt.mpr
    fun x => (centralPrimitive_deriv x).continuousAt
  exact (continuous_const.mul (hc.pow _)).mul (continuous_const.mul pdf_continuous_bridge)

theorem signedPeakDensity_nonneg (d : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ signedPeakDensity d x := by
  rw [signedPeakDensity, centralPrimitive_pos_eq hx]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg measureReal_nonneg _))
    (mul_nonneg zero_le_two (gaussianPDFReal_nonneg _ _ _))

variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem signedPeakDensity_Iic (d : ℕ) [NeZero d] (t : ℝ) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (signedPeakDensity d x))) (Iic t) =
      ENNReal.ofReal (((gaussianReal 0 1).real (Icc (-t) t)) ^ d) := by
  rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  rcases lt_or_ge 0 t with ht | ht
  · have hi := (signedPeakDensity_continuous d).integrableOn_Ioc (μ := volume) (a := 0) (b := t)
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] signedPeakDensity d := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact signedPeakDensity_nonneg d hx.1
    have hd (x : ℝ) : HasDerivAt (fun s => centralPrimitive s ^ d) (signedPeakDensity d x) x :=
      (centralPrimitive_deriv x).pow d
    have hz : centralPrimitive 0 = 0 := by simp [centralPrimitive]
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
        ((signedPeakDensity_continuous d).intervalIntegrable 0 t), hz, zero_pow (NeZero.ne d),
      sub_zero, centralPrimitive_pos_eq ht]
  · rw [Ioc_eq_empty_of_le ht, setLIntegral_empty, unit_mass_nonpositive ht,
      zero_pow (NeZero.ne d), ENNReal.ofReal_zero]

theorem signed_peak_law {v : I → E} (hsv : IsSignedONB v) :
    (stdGaussian E).map (codePeak v) = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x => ENNReal.ofReal (signedPeakDensity d x)) := by
  apply Measure.ext_of_Iic
  intro t
  have he : codePeak v ⁻¹' Iic t = {x | ∀ i, ⟪v i, x⟫ ≤ t} := by
    ext x
    exact codePeak_le_iff v x t
  rw [Measure.map_apply (codePeak_continuous v).measurable measurableSet_Iic, he,
    signedPeakDensity_Iic, ← signedONB_probability v hsv, ofReal_measureReal]

end GaussianOrthoplex
