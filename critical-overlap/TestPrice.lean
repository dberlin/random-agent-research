module
public import IncrementEntropy
public import RadialMass

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal Classical

/-- A reference Brownian path stays below the slowly growing reserve `u`
with probability at most a constant times `u exp(-u/2)`. -/
theorem test_price : ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop,
    normalBand (u / √(duration u:ℝ)) + exp (-u) ≤ C*u*exp (-(u/2)) := by
  let K := √(2/π)+1
  have hk : 0 < K := by unfold K; positivity
  have hlim : Tendsto (fun u : ℝ => u*exp (-(u/2))) atTop (𝓝 0) := by
    have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2))
    simpa only [Function.comp_apply,id_eq,pow_one,mul_zero,← mul_assoc,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      using he.const_mul 2
  have hb : ∀ᶠ u : ℝ in atTop, u / √(duration u:ℝ) ≤ 2 * (u*exp (-(u/2))) := by
    filter_upwards [eventually_gt_atTop 0,tendsto_exp_atTop.eventually_ge_atTop 2] with u hu he
    have hd := duration_pos hu
    have hl : exp (u/2) ≤ 2*√(duration u:ℝ) := by
      rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 2)]
      apply le_sqrt_of_sq_le
      rw [div_pow, sq, ← exp_add,add_halves,duration_eq hu]
      linarith only [he]
    rw [exp_neg, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl hu.le]
  have ht : Tendsto (fun u : ℝ => u / √(duration u:ℝ)) atTop (𝓝[>] 0) := by
    have hp : ∀ᶠ u : ℝ in atTop, 0 < u / √(duration u:ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with u hu
      have := duration_pos hu
      positivity
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩
    have ht' := hlim.const_mul 2
    rw [mul_zero] at ht'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' (hp.mono fun _ h => h.le) hb
  refine ⟨2*K+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hb,(normalBand_slope.comp ht).eventually_le_const
    (by unfold K; linarith : √(2/π) < K)] with u hu hb' hn
  have hu0 := zero_lt_one.trans_le hu
  have hd := duration_pos hu0
  have hx := ((div_le_iff₀ (by positivity : 0 < u / √(duration u:ℝ))).mp hn).trans
    (mul_le_mul_of_nonneg_left hb' hk.le)
  have h₁ := exp_le_exp.mpr (by linarith only [hu0] : -u ≤ -(u/2))
  linarith only [hx,h₁,mul_le_mul_of_nonneg_right hu (exp_pos (-(u/2))).le]

lemma maxwell_tail : Tendsto (fun u : ℝ => maxwell.real (Set.Ioi u)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := maxwell) (s := fun u : ℝ => Set.Ioi u)
    (fun _ => measurableSet_Ioi.nullMeasurableSet) (fun _ _ h => Set.Ioi_subset_Ioi h)
    ⟨0,measure_ne_top _ _⟩
  have he : (⋂ u : ℝ, Set.Ioi u) = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
    (lt_irrefl x) (Set.mem_iInter.mp hx x)
  rw [he,measure_empty] at h
  simpa only [ENNReal.toReal_zero, Function.comp_def, Measure.real] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The loss from the initial Maxwell reserve and the logarithmic price of
the test vanish after division by the log duration. -/
theorem test_recovery (C : ℝ) : Tendsto (fun u : ℝ =>
    1/2 - (log C + log u)/u - maxwell.real (Set.Ioi u)) atTop (𝓝 (1/2)) := by
  have ht := maxwell_tail
  have he := (((tendsto_id.const_div_atTop (log C)).add
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_sub (1/2)).sub ht
  simpa only [id_eq,← add_div,add_zero,sub_zero] using he

end
end CriticalOverlap
