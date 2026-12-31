module

public import LogMarginal

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexGap ApexProfile MeasureTheory Real Filter
variable {m : ℕ}

/-- Lowering the height at fixed base area makes the log-chart smaller.
    This reduces positivity, but not concavity, to a height at most one. -/
lemma weight_pos_all (hm : 0 < m) (X Y : ℝ) : 0 < weight (logs m X Y) := by
  let Z := min Y 0
  have hZ : exp Z < 2 := by
    have h := exp_le_exp.mpr (show Z ≤ 0 from min_le_right _ _)
    rw [exp_zero] at h
    exact h.trans_lt (by norm_num)
  have hp := overlap_pos hm (X-Y+Z) Z hZ
  rw [overlap_integral hm] at hp
  have sub : logs m (X-Y+Z) Z ⊆ logs m X Y := by
    intro x hx
    refine ⟨le_trans ?_ hx.1,hx.2⟩
    rw [simplexCost,simplexCost,add_sub_cancel_right]
    exact add_le_add le_rfl (exp_le_exp.mpr (sub_le_sub_left (min_le_left _ _) _))
  exact (pos_of_mul_pos_right hp (constant_pos m).le).trans_le
    (setIntegral_mono_set (log_integrable hm X Y) (ae_of_all _ fun _ => (exp_pos _).le)
      (Eventually.of_forall sub))

theorem overlap_pos_all (hm : 0 < m) (X Y : ℝ) : 0 < overlap m X Y := by
  rw [overlap_integral hm]
  exact mul_pos (constant_pos m) (weight_pos_all hm X Y)

lemma overlap_mix (hm : 0 < m) (X Y U V : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    a * log (overlap m X Y) + b * log (overlap m U V) ≤
      log (overlap m (a*X+b*U) (a*Y+b*V)) := by
  have e (s t : ℝ) : log (overlap m s t) = log (constant m) + log (weight (logs m s t)) := by
    rw [overlap_integral hm]
    exact log_mul (constant_pos m).ne' (weight_pos_all hm s t).ne'
  have h := weighted_log (logs_closed m X Y) (logs_closed m U V)
    (logs_closed m (a*X+b*U) (a*Y+b*V)) (logs_convex m X Y) (logs_convex m U V)
    (log_integrable hm _ _) (log_integrable hm _ _) (log_integrable hm _ _)
    (weight_pos_all hm _ _) (weight_pos_all hm _ _) (weight_pos_all hm _ _) ha hb hab
    (fun _ hx _ hy => log_mix ha hb hab hx hy)
  rw [e,e,e]
  linarith only [h,congrArg (· * log (constant m)) hab]

/-- Joint log-concavity of the clipped regular pyramid in the manuscript's
    coordinates (log base area, log height). The intercept `c` is the log
    reference area. The apex need not be inside the ball. -/
theorem joint_marginal (hm : 0 < m) (c : ℝ) :
    ConcaveOn ℝ Set.univ (fun p : ℝ × ℝ => log (overlap m (p.1-c+p.2) p.2)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  change a * log (overlap m (x.1-c+x.2) x.2) + b * log (overlap m (y.1-c+y.2) y.2) ≤
    log (overlap m (a*x.1+b*y.1-c+(a*x.2+b*y.2)) (a*x.2+b*y.2))
  rw [show a*x.1+b*y.1-c+(a*x.2+b*y.2) = a*(x.1-c+x.2)+b*(y.1-c+y.2) by
    linarith only [congrArg (· * c) hab]]
  exact overlap_mix hm _ _ _ _ ha hb hab

end PachSelection.LogLift
