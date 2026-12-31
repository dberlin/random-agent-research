module

public import PolarExhaustion

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection MeasureTheory Metric Filter Set
open scoped Topology
variable {m : ℕ}

private lemma aperture_eq (m : ℕ) {r : ℝ} (hr : 0 < r) :
    Integrable (aperture m r) ∧ profile m r = (∫ t, aperture m r t) / ballKappa (m+1) := by
  have hc : IsCompact (clipped (canonical m r hr)) :=
    (standard_chart (scale m r hr)).clipped_compact
  obtain ⟨hi,he⟩ := slice_formula (flat m) (axis_norm m) hc
  have h : aperture m r = fun t => volume.real (slice (flat m) (clipped (canonical m r hr)) t) :=
    funext fun _ => dite_eq_left hr
  rw [h,← canonical_angle m hr,angle,he]
  exact ⟨hi,rfl⟩

/-- The limiting value is the normalized volume of a *hemisphere*,
    not the solid angle of a nondegenerate finite member of the family. -/
theorem profile_limit (m : ℕ) : Tendsto (profile m) atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun r => ∫ t, aperture m r t) atTop (𝓝 (∫ t, upperSlice m t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => volume.real (ballSlice m t))
    · exact (eventually_gt_atTop 0).mono fun _ hr => (aperture_eq m hr).1.aestronglyMeasurable
    · exact (eventually_gt_atTop 0).mono fun _ hr => ae_of_all _ (aperture_upper m hr)
    · exact (slice_formula (flat m) (axis_norm m) (isCompact_closedBall 0 1)).1
    exact aperture_limit m
  rw [upper_integral] at h
  have h' := h.div_const (ballKappa (m+1))
  have hp := ballKappa_pos (Nat.succ_pos m)
  rw [show ballKappa (m+1)/2/ballKappa (m+1) = 1/2 by field_simp] at h'
  exact h'.congr' ((eventually_gt_atTop 0).mono fun _ hr => (aperture_eq m hr).2.symm)

lemma profile_lt_half (hm : 0 < m) {r : ℝ} (hr : 0 ≤ r) : profile m r < 1/2 := by
  have hp : 0 ≤ r+1 := by linarith
  refine lt_of_lt_of_le ((profile_strict hm) hr hp (lt_add_of_pos_right r zero_lt_one)) ?_
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (profile_limit m)
  filter_upwards [eventually_ge_atTop (r+1)] with t ht
  exact (profile_strict hm).monotoneOn hp (hp.trans ht) ht

theorem profile_range (hm : 0 < m) : profile m '' Ioi 0 = Ioo 0 (1/2) := by
  ext p
  constructor
  · rintro ⟨r,hr,rfl⟩
    exact ⟨profile_positive m hr,profile_lt_half hm (le_of_lt hr)⟩
  intro hp
  obtain ⟨r,hr,he⟩ := ((eventually_gt_atTop 0).and
    ((profile_limit m).eventually (Ioi_mem_nhds hp.2))).exists
  have hc := (profile_continuous hm).mono (show Icc 0 r ⊆ Ici 0 from fun _ h => h.1)
  obtain ⟨s,hs,es⟩ := intermediate_value_Ioo hr.le hc
    (show p ∈ Ioo (profile m 0) (profile m r) by rw [profile_zero]; exact ⟨hp.1,he⟩)
  exact ⟨s,hs.1,es⟩

end PachSelection.PolarComparison
