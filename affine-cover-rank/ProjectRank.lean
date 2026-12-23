import FlatSlicing

namespace AffineCoverRank.Flats
open Finset

variable {d : ℕ}

/-- Pulling normals back from the affine image kills exactly the directions in `W`. -/
theorem image_rank (L : Cube d →ₗ[ZMod 2] Cube d) (c : Cube d) (W : Space d)
    (image : ∀ y, (∃ x, L x + c = y) ↔ y + c ∈ perp W) (V : Space d) :
    dim (V.map (tr L)) + dim W = dim (W ⊔ V) := by
  have rangeL : LinearMap.range L = perp W := by
    ext y
    simpa only [LinearMap.mem_range, add_left_inj, add_assoc, add_self_cube, add_zero]
      using image (y + c)
  have kerTr : LinearMap.ker (tr L) = W := by
    rw [← perp_perp W, ← rangeL]
    ext u
    rw [LinearMap.mem_ker, mem_perp]
    constructor
    · rintro h _ ⟨x, rfl⟩
      rw [← dot_tr, h, dot_comm, dot_zero]
    · exact fun h => dot_eq_zero fun x => by rw [dot_tr]; exact h _ ⟨x, rfl⟩
  have e := rank_transfer (tr L) V ⊤
  rw [Submodule.comap_top, inf_top_eq, inf_top_eq, kerTr, eq_sub_iff_add_eq] at e
  have rank : dim (V.map (tr L)) + dim (V ⊓ W) = dim V := by exact_mod_cast e
  rw [sup_comm]
  have := dim_mod V W
  omega

/-- A test constant on cosets of `perp V` factors through `dim V` binary coordinates. -/
theorem small_test (T : Cube d → ℝ) (V : Space d)
    (depends : ∀ x y, x+y ∈ perp V → T x = T y) : sp T ≤ 2 ^ dim V := by
  obtain ⟨g, hg⟩ := (tr_surj _ (inc_inj V)).hasRightInverse
  let f := T ∘ g
  have factor : T = fun x => f (tr (inc V) x + 0) := by
    funext x
    apply depends
    rw [perp, LinearMap.mem_ker, map_add, add_zero, hg _, add_self_cube]
  rw [factor]
  refine (sp_affine _ _ _).trans ?_
  simpa [ZMod.card, sp] using card_le_univ (wsupp f)

end AffineCoverRank.Flats
