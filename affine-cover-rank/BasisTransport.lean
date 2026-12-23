import FlatGeometry
import SpectralTail

namespace AffineCoverRank.Flats
open Finset
variable {n : ℕ}

/-- Choosing coordinates preserves all three measured quantities in the rank bounds. -/
theorem transport_basis (f : Cube n → ℝ) (X Y : Finset (Cube n))
    (e : Cube n ≃ₗ[ZMod 2] Cube n) {δ : ℝ}
    (floor : ∀ z, δ * 2 ^ n ≤ ((X.filter fun x => x + z ∈ Y).card : ℝ)) :
    let g := fun x => f (e.symm x)
    let U := X.image e
    let V := Y.image e
    sp g = sp f ∧ (tbl g U V).rank = (tbl f X Y).rank ∧
      ∀ z, δ * 2 ^ n ≤ ((U.filter fun x => x + z ∈ V).card : ℝ) := by
  intro g U V
  have pull (h : Cube n → ℝ) (A : Cube n ≃ₗ[ZMod 2] Cube n) :
      sp (fun x => h (A x)) ≤ sp h := by
    simpa only [add_zero, LinearEquiv.coe_coe] using sp_affine h A.toLinearMap 0
  have forward (S : Finset (Cube n)) (x : S) : e x.val ∈ S.image e :=
    mem_image.mpr ⟨_,x.property,rfl⟩
  have backward (S : Finset (Cube n)) (x : S.image e) : e.symm x.val ∈ S := by
    obtain ⟨a,ha,h⟩ := mem_image.mp x.property
    rwa [← h, e.symm_apply_apply]
  refine ⟨le_antisymm (pull f e.symm) (by simpa [g] using pull g e), le_antisymm ?_ ?_, ?_⟩
  · have eq : tbl g U V = (tbl f X Y).submatrix
        (fun x : U => ⟨e.symm x.val,backward X x⟩) (fun y : V => ⟨e.symm y.val,backward Y y⟩) := by
      ext x y; simp [tbl,g]
    rw [eq]; exact Matrix.rank_submatrix_le _ _ _
  · have eq : tbl f X Y = (tbl g U V).submatrix
        (fun x : X => ⟨e x.val,forward X x⟩) (fun y : Y => ⟨e y.val,forward Y y⟩) := by
      ext x y; simp [tbl,g]
    rw [eq]; exact Matrix.rank_submatrix_le _ _ _
  · intro z
    refine (floor (e.symm z)).trans (Nat.cast_le.mpr (card_le_card_of_injOn e ?_ e.injective.injOn))
    intro x hx
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨x,hx,rfl⟩,mem_image.mpr ⟨_,hy,by simp⟩⟩

end AffineCoverRank.Flats
