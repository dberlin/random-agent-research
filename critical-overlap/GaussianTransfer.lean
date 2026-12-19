module
public import ChannelScale
public import ChannelMaps
public import ChannelShell
public import ChannelContinuity
public import FiniteChannel
public import GridCoupling
public import CommonRate

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real PaperLib.Probability.Concentration
open scoped Classical Topology symmDiff
variable (s : CriticalSource)

private lemma grid_increasing (ha : 1/2 < s.a) (n : ℕ) {u v : ℝ} (h : u ≤ v) :
    s.maskGrid ha n u ⊆ s.maskGrid ha n v := fun _ hz j => (hz j).trans h

/-- Coupling the two factors separately preserves the conditional channel.
The exceptional probability and the boundary shell are measured before
conditioning, so the estimate needs no lower bound for individual masks. -/
theorem mask_channel_bound (ha : 1/2 < s.a) : ∃ D K : ℝ, 0 < D ∧ 0 < K ∧
    ∀ n : ℕ, 0 < n →
    let l := logLength n
    let h := l^2
    |s.walk.survive n h * s.largeCost n - s.gaussianCost ha n h| ≤
      (1+l) * (s.walk.survive n (h+D*l) - s.walk.survive n (h-D*l) + K/(n+1:ℝ)^2) +
        2 * exp (-l) := by
  obtain ⟨R,A,hr,hA,hx⟩ := s.maskWalk.grid_coupling
  obtain ⟨S,B,hs,hB,hy⟩ := (s.inputWalk ha).grid_coupling
  let a := s.maskWalk.sigma
  let b := (s.inputWalk ha).sigma
  have ha' : 0 < a := s.maskWalk.sigma_pos
  have hb' : 0 < b := (s.inputWalk ha).sigma_pos
  let D := a*R + b*S
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D,A+B,hd,add_pos hA hB,?_⟩
  intro n hn l h
  obtain ⟨μ,_,hm,hg,hu⟩ := hx n hn
  obtain ⟨ν,_,hi,hv,hw⟩ := hy n hn
  have hl : 0 ≤ l := logLength_nonneg n
  let E := s.maskGrid ha n h
  have hE : MeasurableSet E := measurableSet_jointGrid _ _ _ _
  rw [← s.exact_channel ha n, gaussianCost, ← channel_map hm hi hE, ← channel_map hg hv hE]
  apply (channel_continuity μ ν ((hm.measurable.prodMap hi.measurable) hE)
    ((hg.measurable.prodMap hv.measurable) hE) l hl).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← s.joint_survival ha n, ← s.joint_survival ha n, add_div A B]
  have hm' (u : ℝ) : MeasurableSet (s.maskGrid ha n u) := measurableSet_jointGrid _ _ _ _
  refine (shell_error hm hi (hm' _) (hm' _) (s.grid_increasing ha n
    (show h-D*l ≤ h+D*l by linarith only [mul_nonneg hd.le hl]))
      (offGrid n (R*l)) (offGrid n (S*l)) ?_).trans (add_le_add le_rfl (add_le_add hu hw))
  intro x h₁ y h₂ he
  rw [show D*l = a*(R*l)+b*(S*l) by unfold D; ring]
  exact grid_shell ha' hb' x y (fun j => le_of_not_gt fun hj => h₁ ⟨j,hj⟩)
    (fun j => le_of_not_gt fun hj => h₂ ⟨j,hj⟩) he

theorem gaussian_cost_transfer (ha : 1/2 < s.a) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
      (s.walk.survive n (logLength n ^ 2) * s.largeCost n -
        s.gaussianCost ha n (logLength n ^ 2)) / logLength n) atTop (𝓝 0) := by
  obtain ⟨D,K,_,hk,h⟩ := s.mask_channel_bound ha
  have hlim := (s.walk.thin_shell D).add (scaled_error hk.le)
  rw [add_zero] at hlim
  simp only [← mul_add] at hlim
  exact channel_scale _ _ hlim ((eventually_gt_atTop 0).mono h)

/-- The only rate left is a Gaussian one. The normalization corresponds to
the total probability of the event, not the conditional probability for a
typical mask. -/
theorem optima_of_gaussian_cost (ha : 1/2 < s.a) {γ : ℝ}
    (hg : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
      s.gaussianCost ha n (logLength n ^ 2) / logLength n) atTop (𝓝 (√(2/π)/s.walk.sigma*γ))) :
    Tendsto (fun n => (peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n)) /
      logLength n) atTop (𝓝 γ) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n * bestOverlap (s.law n) (s.mask n))
      atTop (𝓝 (√(2 / π) / s.walk.sigma * γ)) := by
  apply s.optima_of_largeCost ha.le
  have hp := s.walk.sigma_pos
  have hc : 0 < √(2/π) / s.walk.sigma := by positivity
  have h := ((s.gaussian_cost_transfer ha).add hg).div s.walk.sharp_survival hc.ne'
  rw [zero_add,mul_div_cancel_left₀ _ hc.ne'] at h
  refine h.congr' ?_
  filter_upwards [s.walk.sharp_survival.eventually_const_lt hc] with n hn
  simp only [Pi.div_apply]
  rw [← add_div, ← mul_add, sub_add_cancel, ← mul_assoc, div_right_comm, mul_div_cancel_left₀ _ hn.ne']

end
end CriticalOverlap.CriticalSource
