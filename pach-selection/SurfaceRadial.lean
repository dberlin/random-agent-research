module

public import PachLiftSlice

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open OrthantWitness MeasureTheory Metric
variable {d : ℕ} {K : Set (ApexSection.V d)}

def unitTrace (K : Set (ApexSection.V d)) : Set (Sphere d) := Subtype.val ⁻¹' K

lemma sector_iff (h : Radial K) {x : ApexSection.V d} (hx : x ≠ 0) :
    x ∈ sector (unitTrace K) ↔ x ∈ ball 0 1 ∩ K := by
  have hn := norm_pos_iff.mpr hx
  constructor
  · rintro ⟨t,ht,_,⟨v,hv,rfl⟩,rfl⟩
    have one : ‖v.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using v.property
    refine ⟨?_,(h t ht.1 _).mpr hv⟩
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,one,mul_one]
    exact ht.2
  · rintro ⟨hb,hk⟩
    rw [mem_ball,dist_zero_right] at hb
    let v : Sphere d := ⟨‖x‖⁻¹ • x,by rw [mem_sphere,dist_zero_right]; exact norm_smul_inv_norm hx⟩
    have hv : v ∈ unitTrace K := (h _ (inv_pos.mpr hn) _).mpr hk
    exact ⟨‖x‖,⟨hn,hb⟩,v.val,⟨v,hv,rfl⟩,smul_inv_smul₀ hn.ne' x⟩

lemma open_trace (hd : 0 < d) (h : Radial K) (m : MeasurableSet (unitTrace K)) :
    volume.real (ball 0 1 ∩ K) = ballKappa d * sphericalMass (unitTrace K) := by
  let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [← sector_mass hd m]
  apply measureReal_congr
  filter_upwards [volume.ae_ne (0 : ApexSection.V d)] with x hx
  exact (sector_iff h hx).symm

/-- The unit sphere itself and the origin have zero ambient volume.
    No regularity of the angular boundary of K is required. -/
theorem closed_trace (hd : 0 < d) (h : Radial K) (m : MeasurableSet (unitTrace K)) :
    volume.real (closedBall 0 1 ∩ K) / ballKappa d = sphericalMass (unitTrace K) := by
  have off : ∀ᵐ x : ApexSection.V d ∂volume, x ∉ sphere 0 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (volume : Measure (ApexSection.V d)) 0 one_ne_zero
  rw [div_eq_iff (ballKappa_pos hd).ne',mul_comm,← open_trace hd h m]
  apply measureReal_congr
  filter_upwards [off] with x hx
  rw [mem_sphere] at hx
  rw [Set.mem_inter_iff,Set.mem_inter_iff,mem_closedBall,mem_ball]
  exact and_congr ⟨fun hle => lt_of_le_of_ne hle hx,fun hlt => hlt.le⟩ Iff.rfl

end PachSelection.LiftBound
