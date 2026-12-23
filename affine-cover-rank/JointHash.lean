import FlatGeometry

namespace AffineCoverRank.Flats
open Module
noncomputable section
variable {d n : ℕ}

theorem joint_hash {I : Type} [Fintype I] (p m : I → ℕ)
    (U : ∀ i, Cube d →ₗ[ZMod 2] Cube (p i)) (B : ∀ i, Finset (Cube (p i)))
    (sep : ∀ i, ∃ L : Cube (p i) →ₗ[ZMod 2] Cube (m i), Set.InjOn L (B i)) :
    ∃ H : Space d, dim H ≤ ∑ i, m i ∧ (∀ x, (∀ i, U i x = 0) → x ∈ perp H) ∧
      ∀ i x y, x + y ∈ perp H → U i x ∈ B i → U i y ∈ B i → U i x = U i y := by
  classical
  choose L hL using sep
  let A : Cube d →ₗ[ZMod 2] (∀ i, Cube (m i)) := LinearMap.pi fun i => (L i).comp (U i)
  refine ⟨perp (LinearMap.ker A), ?_, ?_⟩
  · have rank := A.finrank_range_add_finrank_ker
    have bound := A.range.finrank_le
    rw [Module.finrank_pi_fintype] at bound
    simp at bound rank
    have dual := dim_perp (LinearMap.ker A)
    unfold dim at dual ⊢
    omega
  rw [perp_perp]
  constructor
  · intro x hx
    apply LinearMap.mem_ker.mpr
    funext i
    change L i (U i x) = 0
    rw [hx, map_zero]
  · intro i x y hxy hx hy
    apply hL i hx hy
    rw [← sub_cube, LinearMap.mem_ker, map_sub, sub_eq_zero] at hxy
    exact congrFun hxy i

end
end AffineCoverRank.Flats
