module
public import WienerChannel
public import ChannelContinuity
public import ChannelScale

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology symmDiff

lemma path_subset_grid (a b : ℝ) (n : ℕ) (h : ℝ) :
    pathEvent a b n h ⊆ pathGrid a b n h := by
  intro z hz j
  exact (le_processRunningMax_of_mem_Icc (continuous_blend a b z)
    ⟨bot_le,Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)⟩).trans hz

lemma path_mass {a b : ℝ} (hw : IsPreBrownianReal (blend a b) (WP.prod WP))
    (n : ℕ) (hn : 0 < n) (h : ℝ) :
    (WP.prod WP).real (pathEvent a b n h) = normalBand (h / √(n:ℝ)) := by
  exact (reflected_barrier hw (fun t => (measurable_blend a b t).stronglyMeasurable)
    (continuous_blend a b) (blend_zero a b) (by positivity : 0 < (n:ℝ≥0)) h).trans
      (normalBand_scaled n hn h)

theorem path_survival {a b σ : ℝ} (hw : IsPreBrownianReal (blend a b) (WP.prod WP))
    (hσ : 0 < σ) (d : ℝ) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 * (WP.prod WP).real
      (pathEvent a b n (logLength n ^ 2 / σ + d*logLength n))) atTop (𝓝 (√(2/π) / σ)) := by
  refine (shifted_limit hσ normalBand_slope d).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [path_mass hw n hn]

/-- Integer monitoring and continuous monitoring have asymptotically the
same conditional information cost, including their different normalizers. -/
theorem path_sampling {a b σ : ℝ} (hw : IsPreBrownianReal (blend a b) (WP.prod WP))
    (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
      (channelCost WP WP (pathGrid a b n (logLength n ^ 2 / σ)) -
        pathCost a b n (logLength n ^ 2 / σ)) / logLength n) atTop (𝓝 0) := by
  let h := fun n => logLength n ^ 2 / σ
  let μ := WP.prod WP
  let q (n : ℕ) := μ.real (pathGrid a b n (h n) ∆ pathEvent a b n (h n))
  apply channel_scale _ q _ (Eventually.of_forall fun n => channel_continuity WP WP
    (measurableSet_pathGrid _ _ _ _) (measurableSet_pathEvent _ _ _ _) _ (logLength_nonneg n))
  have ht := ((path_survival hw hσ 1).add (scaled_error (by norm_num : (0:ℝ) ≤ 4))).sub
    (path_survival hw hσ 0)
  simp only [one_mul,zero_mul,add_zero,sub_self,← mul_add,← mul_sub] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun n => mul_nonneg (by positivity) measureReal_nonneg
  filter_upwards [logLength_tendsto.eventually_ge_atTop 6] with n hn
  have hi := (interpolate_barrier hw (fun t => (measurable_blend a b t).stronglyMeasurable)
    (continuous_blend a b) n (h n) (logLength n) (logLength_nonneg n)).2
  have he : q n = μ.real (pathGrid a b n (h n)) - μ.real (pathEvent a b n (h n)) := by
    unfold q
    have hs := path_subset_grid a b n (h n)
    rw [symmDiff_def,Set.sdiff_eq_empty.mpr hs,Set.union_empty,
      measureReal_sdiff hs (measurableSet_pathEvent _ _ _ _)]
  rw [he]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hi.trans (add_le_add le_rfl (interpolation_tail hn)))
    le_rfl) (by positivity)

end
end CriticalOverlap
