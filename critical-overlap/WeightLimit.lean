module
public import RadialWindow

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

lemma finiteWeight_tendsto (a b : ℝ) (d : ℝ≥0) (x v p : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝[>] 0))
    (hp : Tendsto (fun n => p n / (x n * v n)) atTop (𝓝 (√(2 / π)))) (z : WindowSample) :
    Tendsto (fun n => finiteWeight a b d (x n) (v n) (p n) z) atTop (𝓝 (radialWeight a b d z)) := by
  by_cases h : z ∈ clear a b d
  swap
  · simp [finiteWeight,radialWeight,h]
  simp only [finiteWeight,radialWeight,Set.indicator_of_mem h]
  let g := gap a b d z
  have hg : 0 ≤ g := gap_nonneg h
  have hd := (tendsto_dirichletHalfLineKernel_div_nhdsGT_zero (by norm_num : (0:ℝ) < 1) z.1).comp hx
  simp only [div_one] at hd
  have hn : Tendsto (fun n => normalBand (g*v n) / v n) atTop (𝓝 (g * √(2/π))) := by
    rcases hg.eq_or_lt with hzero | hpos
    · have h0 : normalBand 0 = 0 := by
        have he : {x : ℝ | |x| ≤ 0} = {0} := by ext; simp
        have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
        rw [normalBand, he, Measure.real, measure_singleton, ENNReal.toReal_zero]
      simp [← hzero,h0]
    have hgv : Tendsto (fun n => g*v n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [mul_zero] using (tendsto_nhdsWithin_iff.mp hv).1.const_mul g
      · exact (tendsto_nhdsWithin_iff.mp hv).2.mono fun n hn => mul_pos hpos hn
    refine ((normalBand_slope.comp hgv).const_mul g).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, ← mul_div_assoc, mul_div_mul_left _ _ hpos.ne']
  have hc : 0 < √(2/π) := by positivity
  have ht := (hd.mul hn).div hp hc.ne'
  rw [← mul_assoc, mul_div_cancel_right₀ _ hc.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hx).2, (tendsto_nhdsWithin_iff.mp hv).2]
    with n hn hm
  change 0 < x n at hn
  change 0 < v n at hm
  change _ / x n * (_ / v n) / (p n / (x n * v n)) = _ * normalBand (g * v n) / p n
  rw [div_mul_div_comm,div_div_div_cancel_right₀ (by positivity)]

/-- Scheffé's argument in a form allowing the exceptional initial indices
where a conditional density has not yet been defined as a probability law. -/
theorem weight_limit {X : Type} [MeasurableSpace X] (μ : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ)
    (hp : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (h : ∀ᶠ n in atTop, (∀ᵐ x ∂μ, 0 ≤ f n x) ∧ Integrable (f n) μ ∧ (∫ x, f n x ∂μ) = 1)
    (hg : ∀ᵐ x ∂μ, 0 ≤ g x) (hi : Integrable g μ) (hm : (∫ x, g x ∂μ) = 1)
    (u : X → ℝ) (hu : Measurable u) (hb : ∃ C, ∀ x, |u x| ≤ C) :
    Tendsto (fun n => ∫ x, f n x * u x ∂μ) atTop (𝓝 (∫ x, g x * u x ∂μ)) := by
  let F (n : ℕ) (x : X) := min (f n x) (g x)
  have hF (n : ℕ) (hn : Integrable (f n) μ) : AEStronglyMeasurable (F n) μ :=
    (hn.aemeasurable.min hi.aemeasurable).aestronglyMeasurable
  have hf : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hi ?_
    · filter_upwards [h] with n hn using hF n hn.2.1
    · filter_upwards [h] with n hn
      filter_upwards [hn.1,hg] with x hx hy
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
      exact min_le_right _ _
    · filter_upwards [hp] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := g x))
  obtain ⟨C,hC⟩ := hb
  have he := ((hf.const_mul 2).const_sub 2).const_mul C
  rw [hm, mul_one, sub_self, mul_zero] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [h] with n hn
  have integr (q : X → ℝ) (hq : Integrable q μ) : Integrable (fun x => q x * u x) μ := by
    apply (hq.abs.mul_const C).mono' (hq.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
  rw [← integral_sub (integr _ hn.2.1) (integr _ hi)]
  have ha : (∫ x, |f n x-g x| ∂μ) = 2 - 2 * ∫ x, F n x ∂μ := by
    have hi' : Integrable (F n) μ := by
      apply hi.mono' (hF n hn.2.1)
      filter_upwards [hn.1,hg] with x hx hy
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min hx hy)]
      exact min_le_right _ _
    have ha' : (fun x => |f n x-g x|) = fun x => f n x + g x - 2*F n x := by
      funext x
      unfold F
      rcases le_total (f n x) (g x) with h₁|h₁
      · rw [min_eq_left h₁,abs_of_nonpos (sub_nonpos.mpr h₁)]; ring
      · rw [min_eq_right h₁,abs_of_nonneg (sub_nonneg.mpr h₁)]; ring
    rw [ha',integral_sub (f := fun x => f n x + g x) (hn.2.1.add hi) (hi'.const_mul _),integral_add hn.2.1 hi,
      integral_const_mul,hn.2.2,hm,one_add_one_eq_two]
  rw [← ha, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hn.2.1.sub hi).abs.const_mul C)
  exact Eventually.of_forall fun x => by
    rw [← sub_mul,Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)

end
end CriticalOverlap
