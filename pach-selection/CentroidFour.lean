module

public import CentroidDepth
public import PachConeDepth

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open MeasureTheory Module Matrix Set

/-- The public depth-point input for the large four-face comparison.
    Volume is transported by the canonical Euclidean coordinates. -/
theorem grunbaum_four : GrunbaumFour := by
  intro ι inst card K ne op bounded cv
  let E := EuclideanSpace ℝ ι
  let L : E ≃L[ℝ] (ι → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
  have size : finrank ℝ E = 4 := finrank_euclideanSpace.trans card
  have pre (A : Set (ι → ℝ)) : volume.real (L ⁻¹' A) = volume.real A := by
    change volume.real ((WithLp.ofLp : EuclideanSpace ℝ ι → _) ⁻¹' A) = _
    unfold Measure.real
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage_emb
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph.measurableEmbedding]
  have nonempty : (L ⁻¹' K).Nonempty := by
    obtain ⟨x,hx⟩ := ne
    exact ⟨L.symm x,by rw [mem_preimage,L.apply_symm_apply]; exact hx⟩
  have finite : Bornology.IsBounded (L ⁻¹' K) := by
    refine (bounded.isCompact_closure.image L.symm.continuous).isBounded.subset ?_
    exact fun x hx => ⟨L x,subset_closure hx,L.symm_apply_apply x⟩
  have convex : Convex ℝ (L ⁻¹' K) := by
    intro x hx y hy a b ha hb e
    rw [mem_preimage,map_add,map_smul,map_smul]
    exact cv hx hy ha hb e
  obtain ⟨z,hz,depth⟩ := Centroid.four size nonempty (op.preimage L.continuous) finite convex
  refine ⟨L z,hz,?_⟩
  intro u a ha
  let f : E →ₗ[ℝ] ℝ := {
    toFun := fun x => u ⬝ᵥ L x
    map_add' := fun x y => by rw [map_add,dotProduct_add]
    map_smul' := fun c x => by rw [map_smul]; exact dotProduct_smul c u (L x) }
  rw [← pre K,← pre (K ∩ {x | a ≤ u ⬝ᵥ x})]
  exact depth f.toContinuousLinearMap a ha

end PachSelection.Orthant
