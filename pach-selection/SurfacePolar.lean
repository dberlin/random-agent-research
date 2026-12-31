module

public import SurfaceRadial
public import PolarAttainment

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection LiftBound Metric
open OrthantWitness (sphericalMass)
variable {m : ℕ} {C : Cone m}

def sphericalVolume (D : Cone m) := sphericalMass (unitTrace (D : Set (V (m+1))))

lemma Chart.surface {z : V (m+1)} {e : Frame z} {L : Change m} (h : Chart C e L) :
    angle C = sphericalVolume C := by
  apply closed_trace (Nat.succ_pos m)
  · intro r hr x
    refine ⟨fun hx => ?_,fun hx => C.smul_mem hr.le hx⟩
    have h' := C.smul_mem (inv_pos.mpr hr).le hx
    rwa [inv_smul_smul₀ hr.ne'] at h'
  have eq : unitTrace (C : Set (V (m+1))) = Subtype.val ⁻¹' clipped C := by
    ext v
    exact (and_iff_right (sphere_subset_closedBall v.property)).symm
  rw [eq]
  exact h.clipped_compact.isClosed.measurableSet.preimage measurable_subtype_coe

/-- The normalized angular volumes are the spherical measures of the
    primal and the positive dual separately, without an antipodal factor. -/
theorem Simplicial.volumes (h : Simplicial C) :
    angle C = sphericalVolume C ∧ angle (dual C) = sphericalVolume (dual C) := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨_,hz,_,_,pr,du⟩ := polar_coordinates v hv
  obtain ⟨a,b⟩ := paired_charts hz pr du
  exact ⟨a.surface,b.surface⟩

/-- Theorem 8, expressed in normalized surface measure of the regions
    on the sphere. This is not a perimeter or boundary-area constraint. -/
theorem fixed_dual_surface (hm : 0 < m) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ R : Cone m, RegularSimplex R ∧ sphericalVolume (dual R) = p ∧
      ∀ D : Cone m, Simplicial D → sphericalVolume (dual D) = p →
        sphericalVolume D ≤ sphericalVolume R ∧
        (sphericalVolume D = sphericalVolume R ↔ Congruent D R) := by
  obtain ⟨R,reg,dp,opt⟩ := fixed_dual_maximum hm hp hp'
  obtain ⟨a,b⟩ := reg.simplicial.volumes
  refine ⟨R,reg,b.symm.trans dp,fun D hd he => ?_⟩
  rw [← hd.volumes.1,← a]
  exact opt D hd (hd.volumes.2.trans he)

end PachSelection.PolarComparison
