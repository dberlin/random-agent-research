module

public import Mathlib

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics

namespace GaussianOrthoplex

private theorem strip_linear_limit {a b : ℝ → ℝ} {t D : ℝ}
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 t)) (hb : Tendsto b (𝓝[≠] 0) (𝓝 t))
    (hw : Tendsto (fun r => (b r - a r) / r) (𝓝[≠] 0) (𝓝 D))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun r => (∫ s in a r..b r, f s) / r) (𝓝[≠] 0) (𝓝 (D * f t)) := by
  have ho := intervalIntegral.integral_sub_linear_isLittleO_of_tendsto_ae
    (hf.stronglyMeasurableAtFilter volume (𝓝 t)) (hf.continuousAt.tendsto.mono_left inf_le_left) ha hb
  have hO : (b - a) =O[𝓝[≠] (0 : ℝ)] (fun r => r) := by
    refine isBigO_of_div_tendsto_nhds ?_ D hw
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun he => (hr he).elim
  have h := (ho.trans_isBigO hO).tendsto_div_nhds_zero.add (hw.mul_const (f t))
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  ring

/-- On a shrinking strip all other facet indicators eventually freeze at the base point. -/
theorem strip_limit {a b : ℝ → ℝ} {t D : ℝ}
    (ha : Tendsto a (𝓝[≠] 0) (𝓝 t)) (hb : Tendsto b (𝓝[≠] 0) (𝓝 t))
    (hw : Tendsto (fun r => (b r - a r) / r) (𝓝[≠] 0) (𝓝 D))
    {f : ℝ → ℝ → ℝ} {c : ℝ}
    (hfreeze : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, t), f z.1 z.2 = c) :
    Tendsto (fun r => (∫ s in a r..b r, gaussianPDFReal 0 1 s * f r s) / r)
      (𝓝[≠] 0) (𝓝 (D * (gaussianPDFReal 0 1 t * c))) := by
  have hc : Continuous (fun s => gaussianPDFReal 0 1 s * c) := by
    unfold gaussianPDFReal
    fun_prop
  refine (strip_linear_limit ha hb hw hc).congr' ?_
  rw [Filter.Eventually, nhds_prod_eq, mem_prod_iff] at hfreeze
  obtain ⟨U, hU, V, hV, hsub⟩ := hfreeze
  have hu : U ∈ 𝓝[≠] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds hU
  filter_upwards [hu, tendsto_smallSets_iff.mp (ha.uIcc hb) V hV] with r hr hs
  refine congrArg (fun y => y / r) (intervalIntegral.integral_congr fun s h => ?_)
  have he : f r s = c := hsub (show (r, s) ∈ U ×ˢ V from ⟨hr, hs h⟩)
  rw [he]

theorem strip_bound (a b r : ℝ) {f : ℝ → ℝ} (hf : ∀ s, ‖f s‖ ≤ 1) :
    ‖(∫ s in a..b, gaussianPDFReal 0 1 s * f s) / r‖ ≤
      gaussianPDFReal 0 1 0 * |(b - a) / r| := by
  have hpdf (s : ℝ) : gaussianPDFReal 0 1 s ≤ gaussianPDFReal 0 1 0 := by
    unfold gaussianPDFReal
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    simp only [NNReal.coe_one, mul_one, sub_zero]
    linarith only [sq_nonneg s]
  rw [norm_div, Real.norm_eq_abs r, abs_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (intervalIntegral.norm_integral_le_of_norm_le_const ?_)
    (abs_nonneg _)
  intro s _
  rw [norm_mul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact (mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hf s)).trans (hpdf s)

end GaussianOrthoplex
