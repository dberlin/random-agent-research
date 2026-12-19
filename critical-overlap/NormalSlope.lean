module
public import GridLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology

/-- A centered Gaussian of variance `n` is the pushforward by multiplication by `√n`. -/
theorem normalBand_scaled (n : ℕ) (hn : 0 < n) (h : ℝ) :
    (gaussianReal 0 (n : ℝ≥0)).real {z : ℝ | |z| ≤ h} = normalBand (h / √(n : ℝ)) := by
  have hs : 0 < √(n : ℝ) := by positivity
  have hv : NNReal.mk ((√(n : ℝ)) ^ 2) (sq_nonneg _) = n := by
    ext
    simp [Real.sq_sqrt]
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(n : ℝ))
  rw [mul_zero, mul_one, hv] at hm
  rw [← hm, normalBand, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  have he : (√(n : ℝ) * ·) ⁻¹' {z : ℝ | |z| ≤ h} = {z : ℝ | |z| ≤ h / √(n : ℝ)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hs, le_div_iff₀ hs,
      mul_comm (√(n : ℝ))]
  rw [he]

/-- At zero the right slope of the symmetric band mass is twice the standard density. -/
theorem normalBand_slope : Tendsto (fun x : ℝ => normalBand x / x) (𝓝[>] 0)
    (𝓝 (Real.sqrt (2 / Real.pi))) := by
  let f := gaussianPDFReal 0 1
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  let F := fun u : ℝ => ∫ t in (0 : ℝ)..u, f t
  have hd : HasDerivAt F (f 0) 0 := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hn : HasDerivAt (fun x => F (-x)) (f 0 * (-1)) 0 := by
    have hd' : HasDerivAt F (f 0) (-(0 : ℝ)) := by simpa using hd
    simpa [Function.comp_def] using hd'.comp (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg
  have hval : f 0 - f 0 * (-1) = √(2 / π) := by
    simp [f, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hval]
  refine (hd.sub hn).tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have he : {z : ℝ | |z| ≤ x} = Set.Icc (-x) x := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have hb : normalBand x = ∫ t in -x..x, f t := by
    rw [normalBand, he, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
      intervalIntegral.integral_of_le (by linarith : -x ≤ x), integral_Icc_eq_integral_Ioc]
  simp only [Pi.sub_apply, zero_add, neg_zero, sub_self, sub_zero, smul_eq_mul, hb, F,
    intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable 0 (-x)), div_eq_mul_inv, mul_comm x⁻¹]

end
end CriticalOverlap
