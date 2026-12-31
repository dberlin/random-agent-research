module

public import PachPolarRigidity

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Real MeasureTheory Metric
open scoped RealInnerProductSpace
variable {m : ℕ} {z : V (m+1)} {e : Frame z} {C D : Cone m} {L : Change m}

/-- This particular regular family suffices to represent all dual angles
of simplicial cones. -/
def canonical (m : ℕ) (r : ℝ) (hr : 0 < r) := generated (flat m) (scale m r hr)

lemma canonical_angle (m : ℕ) {r : ℝ} (hr : 0 < r) : angle (canonical m r hr) = profile m r :=
  profile_eq (standard_chart _)

lemma canonical_dual (m : ℕ) {r : ℝ} (hr : 0 < r) :
    dual (canonical m r hr) = canonical m (((m:ℝ)+1)/r) (by positivity) := by
  obtain ⟨hp,hd⟩ := generated_sections (axis_norm m) (flat m) (scale m r hr)
  have h := (paired_charts (axis_norm m) hp hd).2.determined
  rw [opposite_scale] at h
  exact h

lemma Congruent.angle_eq (h : Congruent C D) : angle C = angle D := by
  obtain ⟨U,hU⟩ := h
  have he : clipped C = U ⁻¹' clipped D := by
    ext x
    simp only [clipped,Set.mem_preimage,Set.mem_inter_iff,mem_closedBall,dist_zero_right,U.norm_map,
      ← hU]
    refine and_congr_right fun _ => ⟨fun h => ⟨x,h,rfl⟩,?_⟩
    rintro ⟨y,hy,he⟩
    exact U.injective he ▸ hy
  rw [angle,angle,Measure.real,he,U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding]
  rfl

lemma same_volume_scale (L : Change m) (hm : 0 < m) :
    ∃ (r : ℝ) (hr : 0 < r), volume.real (simplex (shape L)) =
      volume.real (simplex (shape (scale m r hr))) := by
  have hp := abs_pos.mpr (change_det_ne L)
  refine ⟨|LinearMap.det L.toLinearMap| ^ ((m:ℝ)⁻¹),Real.rpow_pos_of_pos hp _,?_⟩
  rw [shape_volume,scale_volume,Real.rpow_inv_natCast_pow hp.le hm.ne']

lemma equal_volume_profile (hm : 0 < m) (ft : 2 ≤ m → FejesToth m) (h : Chart C e L)
    {r : ℝ} (hr : 0 < r) (hv : volume.real (simplex (shape L)) =
      volume.real (simplex (shape (scale m r hr)))) : angle C ≤ profile m r := by
  rw [← canonical_angle m hr]
  exact angle_le hm ft h (standard_chart _) (scale_regular hr) hv

/-- Restore the dual volume, then characterize equality. The scalar
profile comparison is strict as soon as the second dilation is nontrivial. -/
theorem fixed_dual_transfer (hm : 0 < m) (ft : 2 ≤ m → FejesToth m)
    (h : Chart C e L) (hd : Chart (dual C) e (opposite L)) :
    ∃ (s : ℝ) (hs : 0 < s), angle (dual C) = angle (dual (canonical m s hs)) ∧
      angle C ≤ angle (canonical m s hs) ∧
      (angle C = angle (canonical m s hs) ↔ Congruent C (canonical m s hs)) := by
  obtain ⟨r,hr,hv⟩ := same_volume_scale L hm
  have hv' := opposite_volume_eq hv
  rw [opposite_scale] at hv'
  have ha := equal_volume_profile hm ft h hr hv
  have hb := equal_volume_profile hm ft hd (show 0 < ((m:ℝ)+1)/r by positivity) hv'
  obtain ⟨s,hrs,he⟩ := restore_dual hm hr (angle_positive hd) hb
  have hs := hr.trans_le hrs
  refine ⟨s,hs,?_,?_,⟨?_,Congruent.angle_eq⟩⟩
  · rw [canonical_dual,canonical_angle,he]
  · rw [canonical_angle]
    exact ha.trans ((profile_strict hm).monotoneOn hr.le hs.le hrs)
  · intro h₁
    rw [canonical_angle] at h₁
    have hrs' : r = s := hrs.eq_or_lt.resolve_right fun hlt =>
      ((profile_strict hm) hr.le hs.le hlt).not_ge (h₁ ▸ ha)
    subst s
    exact paired_rigidity hm ft h hd hr hv h₁ he.symm

lemma canonical_unique (hm : 0 < m) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : angle (dual (canonical m r hr)) = angle (dual (canonical m s hs))) : r = s := by
  rw [canonical_dual,canonical_dual,canonical_angle,canonical_angle] at h
  have he := (profile_strict hm).injOn
    (show ((m:ℝ)+1)/r ∈ Set.Ici (0:ℝ) from (div_pos (by positivity) hr).le)
    (show ((m:ℝ)+1)/s ∈ Set.Ici (0:ℝ) from (div_pos (by positivity) hs).le) h
  rw [div_eq_div_iff hr.ne' hs.ne'] at he
  exact (mul_left_cancel₀ (show (m:ℝ)+1 ≠ 0 by positivity) he).symm

end PachSelection.PolarComparison
