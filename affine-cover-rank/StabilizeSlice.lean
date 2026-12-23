import RestrictFlat
import ProjectRank

namespace AffineCoverRank.Flats
open Finset
noncomputable section
variable {n : ℕ}

/-- Slice by the additional normals in `J`, paying only for the increase in rank. -/
theorem stabilize_slice (h : Cube n → ℝ) (A : Cube n →ₗ[ZMod 2] Cube n) (W J : Space n)
    (ha : LinearMap.range A = perp W) (le : W ≤ J) :
    ∃ (L : Cube n →ₗ[ZMod 2] Cube n) (c : Cube n), LinearMap.range (A.comp L) = perp J ∧
      sp h ≤ 4^(dim J - dim W) * sp (fun x => h (L x+c)) := by
  have rank := image_rank A 0 W (fun y => by
    rw [← ha]; simp only [add_zero, LinearMap.mem_range]) J
  rw [sup_eq_right.mpr le] at rank
  obtain ⟨L,c,hl,_,_,hs⟩ := restrict_flat h (J.map (tr A))
  refine ⟨L,c,?_,?_⟩
  · rw [LinearMap.range_comp, hl, perp_map, Submodule.map_comap_eq, ha,
      inf_eq_right.mpr (perp_anti le)]
  · rwa [← rank, Nat.add_sub_cancel]

lemma scope_comp (A L : Cube n →ₗ[ZMod 2] Cube n) (K : Space n) :
    K.map (tr (A.comp L)) = (K.map (tr A)).map (tr L) := by
  have ht : tr (A.comp L) = (tr L).comp (tr A) := by
    apply LinearMap.ext
    intro u
    funext i
    exact (dot_tr A u (L (Pi.single i 1))).symm
  rw [ht, Submodule.map_comp]

theorem shrink_width (A L : Cube n →ₗ[ZMod 2] Cube n) (K : Space n) :
    dim (K.map (tr (A.comp L))) ≤ dim (K.map (tr A)) := by
  rw [scope_comp]
  exact Submodule.finrank_map_le _ _

end
end AffineCoverRank.Flats
