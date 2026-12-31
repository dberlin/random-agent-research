module

public import SurfaceRadial
public import PachConeAngle

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open LiftBound MeasureTheory Metric WithLp
open OrthantWitness (sphericalMass)
open scoped RealInnerProductSpace
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

lemma cap_coordinates (S : Set (Fin d → ℝ)) :
    volume.real (cap S) = volume.real (ball (0:E) 1 ∩ WithLp.ofLp ⁻¹' S) := by
  have eq : (WithLp.ofLp : E → _) ⁻¹' cap S = ball 0 1 ∩ WithLp.ofLp ⁻¹' S := by
    ext x
    have e : x.ofLp ⬝ᵥ x.ofLp = ‖x‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,dotProduct]
      exact Finset.sum_congr rfl fun _ _ => (sq _).symm
    change x.ofLp ∈ S ∧ x.ofLp ⬝ᵥ x.ofLp < 1 ↔ x ∈ ball 0 1 ∩ WithLp.ofLp ⁻¹' S
    rw [Set.mem_inter_iff,mem_ball,dist_zero_right,e,and_comm]
    exact and_congr (by constructor <;> intro h <;> nlinarith [norm_nonneg x]) Iff.rfl
  rw [← eq,Measure.real,Measure.real,(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage_emb
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph.measurableEmbedding]

/-- The constant in the radial layer-cake formula cancels against the
    entire unit ball, including in dimension one. -/
theorem gaussian_surface (hd : 0 < d) {S : Set (Fin d → ℝ)} (hs : MeasurableSet S)
    (hr : radialSet S) :
    (iid (Fin d)).real S = sphericalMass (unitTrace ((WithLp.ofLp : E → _) ⁻¹' S)) := by
  let K := (WithLp.ofLp : E → _) ⁻¹' S
  have radial : Radial K := fun r h x => hr r h x.ofLp
  have m : MeasurableSet (unitTrace K) := (hs.preimage
    (PiLp.volume_preserving_ofLp (Fin d)).measurable).preimage measurable_subtype_coe
  obtain ⟨c,_,count⟩ := cone_volume (Fin d)
  have unit := count Set.univ MeasurableSet.univ (by intro r _ x; simp)
  have one : (iid (Fin d)).real Set.univ = 1 := by unfold iid; exact probReal_univ
  rw [one,cap_coordinates,Set.preimage_univ,Set.inter_univ] at unit
  have coef : c * ballKappa d = 1 := by
    let : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rw [ballKappa,Measure.addHaar_closedBall_eq_addHaar_ball]
    exact unit.symm
  rw [count S hs hr,cap_coordinates,open_trace hd radial m,← mul_assoc,coef,one_mul]

end PachSelection.Orthant
