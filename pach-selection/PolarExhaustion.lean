module

public import PolarHemisphere

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection MeasureTheory Metric Filter
open scoped Topology Pointwise
variable {m : ℕ}

/-- The transverse simplex grows with the scale `r` and with the height
    `t`. The needed scale is allowed to diverge at the equator. -/
lemma fills_slice (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ r : ℝ in atTop, ∀ hr : 0 < r,
      ballSlice m t ⊆ t • simplex (shape (scale m r hr)) := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (model_interior m))
  filter_upwards [eventually_gt_atTop (1/(t*ε))] with r h hr
  rw [shape_image]
  intro x hx
  have hx' := mem_closedBall_zero_iff.mp (ballSlice_small m t hx)
  have hs : 1 < t*r*ε := by linarith only [(div_lt_iff₀ (mul_pos ht hε)).mp h]
  have hp := mul_pos ht hr
  have member : (t*r)⁻¹ • x ∈ model m := by
    apply he
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_lt_iff₀ hp]
    exact hx'.trans_lt hs
  refine ⟨_,⟨_,member,rfl⟩,?_⟩
  rw [scale_apply]
  change t • r • (t*r)⁻¹ • x = x
  rw [smul_smul,smul_inv_smul₀ hp.ne']

def aperture (m : ℕ) (r t : ℝ) :=
  if hr : 0 < r then volume.real (slice (flat m) (clipped (canonical m r hr)) t) else 0

lemma aperture_full (m : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ r : ℝ in atTop, aperture m r t = upperSlice m t := by
  filter_upwards [fills_slice m ht,eventually_gt_atTop 0] with r h hr
  have eq : slice (flat m) (clipped (canonical m r hr)) t = ballSlice m t := by
    change ballSlice m t ∩ slice (flat m) (generated (flat m) (scale m r hr) : Set (V (m+1))) t = _
    rw [(standard_chart (scale m r hr)).slice_positive ht,Set.inter_eq_left.mpr (h hr)]
  rw [aperture,dite_eq_left hr,eq,upperSlice,ite_eq_left ht]

lemma aperture_limit (m : ℕ) : ∀ᵐ t : ℝ ∂volume,
    Tendsto (fun r => aperture m r t) atTop (𝓝 (upperSlice m t)) := by
  filter_upwards [volume.ae_ne (0:ℝ)] with t ht
  apply tendsto_const_nhds.congr'
  rcases ht.lt_or_gt with h|h
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have e := slice_empty (standard_chart (scale m r hr)) (Or.inl h)
    rw [aperture,dite_eq_left hr,canonical,e,measureReal_empty,upperSlice,ite_eq_right h.not_gt]
  · exact (aperture_full m h).mono fun _ e => e.symm

lemma aperture_upper (m : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖aperture m r t‖ ≤ volume.real (ballSlice m t) := by
  rw [aperture,dite_eq_left hr,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (fun _ h => h.1) (ballSlice_finite m t)

end PachSelection.PolarComparison
