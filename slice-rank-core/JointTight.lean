module

public import JointCube

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z] [Fintype J]

omit [Fintype J] in
/-- A nonzero vector common to all subspaces attaining the price. Avoiding
this vector saves at least one dimension. -/
theorem tight_witness (T : J → V →ₗ[F] Z) (e : ℕ) (price : Price T e) (pos : 0 < e)
    (dim : e < finrank F V) :
    ∃ v : V, v ≠ 0 ∧ ∀ (U : Submodule F V) (B : Submodule F Z),
      (∀ j, U.map (T j) ≤ B) → v ∉ U → finrank F U ≤ finrank F B + (e - 1) := by
  let tight (n : ℕ) := ∃ (W : Submodule F V) (C : Submodule F Z),
    finrank F W = n ∧ (∀ j, W.map (T j) ≤ C) ∧ finrank F W = finrank F C + e
  by_cases h : ∃ n, tight n
  · obtain ⟨W, C, hmin, hW, hWC⟩ := Nat.find_spec h
    have : Nontrivial W := finrank_pos_iff.mp (show 0 < finrank F W by omega)
    obtain ⟨v, hv⟩ := exists_ne (0 : W)
    refine ⟨v, fun heq => hv (Subtype.ext heq), ?_⟩
    intro U B hU hnot
    -- Intersections of tight pairs are tight: the sum cannot exceed the price.
    have hs := price (W ⊔ U) (C ⊔ B) (fun j => by
      rw [Submodule.map_sup]
      exact sup_le_sup (hW j) (hU j))
    have hi (j : J) : (W ⊓ U).map (T j) ≤ C ⊓ B :=
      le_inf ((map_mono inf_le_left).trans (hW j)) ((map_mono inf_le_right).trans (hU j))
    have hbound := price _ _ hi
    have hV := finrank_sup_add_finrank_inf_eq W U
    have hZ := finrank_sup_add_finrank_inf_eq C B
    by_contra! fail
    have heq : finrank F ↥(W ⊓ U) = finrank F ↥(C ⊓ B) + e := by omega
    have hle : finrank F W ≤ finrank F ↥(W ⊓ U) :=
      hmin.le.trans (Nat.find_min' h ⟨_, _, rfl, hi, heq⟩)
    have eq : W ⊓ U = W := Submodule.eq_of_le_of_finrank_le inf_le_left hle
    exact hnot (inf_eq_left.mp eq v.property)
  · have : Nontrivial V := finrank_pos_iff.mp (pos.trans dim)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨v, hv, ?_⟩
    intro U B hU _
    have hle := price U B hU
    have hne : finrank F U ≠ finrank F B + e := fun heq => h ⟨_, U, B, rfl, hU, heq⟩
    omega

#check tight_witness
#print axioms tight_witness
end SliceCore.Block.JointKernel
