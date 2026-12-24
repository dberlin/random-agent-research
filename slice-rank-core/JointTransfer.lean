module

public import JointHalf

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {F V Z : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]

/-- Transferring the image of `U` into `B` conserves their total dimension. -/
theorem transfer_dim (T : V →ₗ[F] Z) (U : Submodule F V) (B : Submodule F Z) :
    finrank F U + finrank F B =
      finrank F (U ⊓ B.comap T : Submodule F V) + finrank F (B ⊔ U.map T : Submodule F Z) := by
  have rank (A : Submodule F V) :
      finrank F (A.map T) + finrank F (A ⊓ T.ker : Submodule F V) = finrank F A := by
    have r := (T.comp A.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp, range_subtype, LinearMap.ker_comp] at r
    have d := (LinearEquiv.ofInjective (A.subtype.comp (T.ker.comap A.subtype).subtype)
      (A.subtype_injective.comp (T.ker.comap A.subtype).subtype_injective)).finrank_eq
    rw [LinearMap.range_comp, range_subtype, map_comap_eq, range_subtype] at d
    rwa [d] at r
  have image : (U ⊓ B.comap T).map T = B ⊓ U.map T := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hb⟩, rfl⟩
      exact ⟨hb, x, hx, rfl⟩
    · rintro ⟨hb, x, hx, rfl⟩
      exact ⟨x, ⟨hx, hb⟩, rfl⟩
  have r := rank (U ⊓ B.comap T)
  rw [image, inf_assoc, inf_eq_right.mpr T.ker_le_comap] at r
  have := rank U
  have := finrank_sup_add_finrank_inf_eq B (U.map T)
  omega

/-- If `T` maps `K` into `I`, transfer can only increase the total intersection dimension. -/
theorem inter_gain (T : V →ₗ[F] Z) (U K : Submodule F V) (B I : Submodule F Z)
    (h : K.map T ≤ I) :
    finrank F (K ⊓ U : Submodule F V) + finrank F (I ⊓ B : Submodule F Z) ≤
      finrank F (K ⊓ (U ⊓ B.comap T) : Submodule F V) +
      finrank F (I ⊓ (B ⊔ U.map T) : Submodule F Z) := by
  rw [transfer_dim T (K ⊓ U) (I ⊓ B), inf_assoc]
  exact Nat.add_le_add
    (finrank_mono (inf_le_inf_left _ (inf_le_inf_left _ (comap_mono inf_le_right))))
    (finrank_mono (le_inf (sup_le inf_le_left ((map_mono inf_le_left).trans h))
      (sup_le_sup inf_le_right (map_mono inf_le_right))))

#check transfer_dim
#print axioms transfer_dim
#check inter_gain
#print axioms inter_gain

end SliceCore.Block.JointKernel
end
