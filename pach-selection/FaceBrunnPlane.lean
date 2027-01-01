module

public import FaceBrunnProduct

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.PlanarBM
open MeasureTheory Set Real

abbrev E := EuclideanSpace ℝ (Fin 2)

def coords : E ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

lemma coords_preserving : MeasurePreserving coords volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

lemma coords_area {A : Set E} (hA : IsCompact A) : volume.real (coords '' A) = volume.real A := by
  have hh := coords_preserving.measureReal_preimage (hA.image coords.continuous).measurableSet.nullMeasurableSet
  rw [Set.preimage_image_eq _ coords.injective] at hh
  exact hh.symm

/-- Weighted planar Brunn–Minkowski for arbitrary positive-area compact
sets.  The target can be any compact containing the stated weighted sums. -/
theorem compact_plane (A B C : Set E) (hA : IsCompact A) (hB : IsCompact B) (hC : IsCompact C)
    (pa : 0 < volume.real A) (pb : 0 < volume.real B) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b = 1) (hs : ∀ x ∈ A, ∀ y ∈ B, a • x+b • y ∈ C) :
    a*√(volume.real A)+b*√(volume.real B) ≤ √(volume.real C) := by
  rw [← coords_area hA,← coords_area hB,← coords_area hC]
  refine compact_product (hA.image coords.continuous) (hB.image coords.continuous)
    (hC.image coords.continuous) (by rwa [coords_area hA]) (by rwa [coords_area hB]) ha hb hab ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,hs x hx y hy,by rw [map_add,map_smul,map_smul]⟩

end PachSelection.Orthant.PlanarBM
