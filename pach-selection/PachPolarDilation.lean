module

public import PachPolarIncrement

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Real Metric MeasureTheory Filter
variable {m : ℕ}

lemma standard_chart (L : Change m) : Chart (generated (flat m) L) (flat m) L := by
  obtain ⟨hp,hd⟩ := generated_sections (axis_norm m) (flat m) L
  exact (paired_charts (axis_norm m) hp hd).1

lemma profile_positive (m : ℕ) {r : ℝ} (hr : 0 < r) : 0 < profile m r := by
  have h := standard_chart (scale m r hr)
  rw [← profile_eq h]; exact angle_positive h

lemma profile_strict (hm : 0 < m) : StrictMonoOn (profile m) (Set.Ici 0) := by
  intro r hr s _ hrs
  have hr' : 0 ≤ r := hr
  have hs := hr'.trans_lt hrs
  rcases hr'.eq_or_lt with h|h
  · rw [← h,profile_zero]; exact profile_positive m hs
  have hr₁ := standard_chart (scale m r h)
  have hs₁ := standard_chart (scale m s hs)
  rw [← profile_eq hr₁,← profile_eq hs₁]
  apply angle_strict hr₁ hs₁ (scale_nested h hs hrs.le)
  rw [scale_volume,scale_volume]
  exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hrs h.le hm.ne') (model_positive m)

lemma profile_dist (hm : 0 < m) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (profile m s) (profile m r) ≤
    dist (s^m*volume.real (model m)/ballKappa (m+1)) (r^m*volume.real (model m)/ballKappa (m+1)) := by
  suffices h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → dist (profile m b) (profile m a) ≤
      dist (b^m*volume.real (model m)/ballKappa (m+1)) (a^m*volume.real (model m)/ballKappa (m+1)) by
    rcases le_total r s with hrs|hrs
    · exact h r s hr hrs
    · simpa only [dist_comm (profile m r),dist_comm (r^m*volume.real (model m)/ballKappa (m+1))]
        using h s r hs hrs
  intro a b ha hab
  have hp := (profile_strict hm).monotoneOn (show a ∈ Set.Ici (0:ℝ) from ha)
    (show b ∈ Set.Ici (0:ℝ) from ha.trans hab) hab
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hp),← sub_div,← sub_mul]
  exact (profile_increment hm ha hab).trans (le_abs_self _)

/-- Continuity at zero is included. Integrating an indicator of the
height interval gives a direct bound by the increment of base volume. -/
theorem profile_continuous (hm : 0 < m) : ContinuousOn (profile m) (Set.Ici 0) := by
  have hc : Continuous (fun t : ℝ => t^m*volume.real (model m)/ballKappa (m+1)) := by fun_prop
  intro r hr
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := r)) ε hε
  exact ⟨δ,hδ,fun _ hs h => (profile_dist hm hr hs).trans_lt (hd h)⟩

/-- First restore the dual by dialing *down* its scale. The reciprocal
primal scale then grows, strictly unless both comparisons were equal. -/
theorem restore_dual (hm : 0 < m) {r p : ℝ} (hr : 0 < r) (hp : 0 < p)
    (hle : p ≤ profile m (((m:ℝ)+1)/r)) :
    ∃ s : ℝ, r ≤ s ∧ profile m (((m:ℝ)+1)/s) = p := by
  let n := (m:ℝ)+1
  have hn : 0 < n := by unfold n; positivity
  have h₀ := div_pos hn hr
  have hc : ContinuousOn (profile m) (Set.Icc 0 (n/r)) :=
    (profile_continuous hm).mono (fun _ hx => hx.1)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc h₀.le hc
    (show p ∈ Set.Icc (profile m 0) (profile m (n/r)) from ⟨by rw [profile_zero]; exact hp.le,hle⟩)
  have ht' : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h,profile_zero] at he; exact hp.ne he)
  exact ⟨n/t,(le_div_iff₀ ht').mpr (by rw [mul_comm]; exact (le_div_iff₀ hr).mp ht.2),by
    change profile m (n/(n/t)) = p
    rw [div_div_cancel₀ hn.ne',he]⟩

end PachSelection.PolarComparison
