import FlatLoss
import ProjectRank

namespace AffineCoverRank.Flats
open Finset Real
noncomputable section
variable {n d : ℕ}

theorem residual_partition (W K : Space n) (A : Cube d →ₗ[ZMod 2] Cube n)
    (ha : LinearMap.range A = perp W) (z : Cube n) :
    ∃ q : Cube (dim (K.map (tr A))) → Cube d,
      (∀ j, tr (inc (K.map (tr A))) (q j) = j) ∧
      ∀ x, x + z ∈ perp (W ⊓ K) → ∃! j, x + (A (q j) + z) ∈ perp K := by
  obtain ⟨q, hq⟩ := (tr_surj _ (inc_inj (K.map (tr A)))).hasRightInverse
  refine ⟨q, hq, fun x hx => ?_⟩
  rw [perp_inf, ← ha] at hx
  obtain ⟨_, ⟨u, rfl⟩, v, hv, he⟩ := Submodule.mem_sup.mp hx
  have index (j) : x + (A (q j) + z) ∈ perp K ↔ j = tr (inc (K.map (tr A))) u := by
    rw [add_comm (A (q j)), ← add_assoc, ← he, add_comm (A u), add_assoc,
      Submodule.add_mem_iff_right _ hv, ← map_add, ← Submodule.mem_comap, ← perp_map,
      perp, LinearMap.mem_ker, ← sub_cube, map_sub, hq j, sub_eq_zero, eq_comm]
  exact ⟨_, (index _).mpr rfl, fun j hj => (index j).mp hj⟩

theorem residual_dim (W K : Space n) (A : Cube d →ₗ[ZMod 2] Cube n)
    (ha : LinearMap.range A = perp W) :
    dim (perp K) + dim (K.map (tr A)) = dim (perp (W ⊓ K)) := by
  have kerTr : LinearMap.ker (tr A) = W := by
    rw [← perp_perp W, ← ha]
    ext u
    rw [LinearMap.mem_ker, mem_perp]
    constructor
    · rintro h _ ⟨x, rfl⟩
      rw [← dot_tr, h, dot_comm, dot_zero]
    · exact fun h => dot_eq_zero fun x => by rw [dot_tr]; exact h _ ⟨x, rfl⟩
  have e := rank_transfer (tr A) K ⊤
  rw [Submodule.comap_top, inf_top_eq, inf_top_eq, kerTr, eq_sub_iff_add_eq] at e
  have rank : dim (K.map (tr A)) + dim (K ⊓ W) = dim K := by exact_mod_cast e
  rw [inf_comm] at rank
  have := dim_perp K
  have := dim_perp (W ⊓ K)
  omega

end
end AffineCoverRank.Flats
