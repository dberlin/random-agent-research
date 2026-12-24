module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
namespace SliceCore.Block.Joint
open Module Submodule

variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [Fintype I]

/-- Keep original generators rather than a new basis of their span. In particular
any factorization constraints on the individual generators survive the exchange. -/
theorem exchange_generators (g : I → V) (C : Submodule F V) :
    ∃ (J : Type) (_ : Fintype J) (u : J → I), Function.Injective u ∧
      span F (Set.range g) ≤ span F (Set.range (g ∘ u)) ⊔ C ∧
      Fintype.card J + finrank F (span F (Set.range g) ⊓ C : Submodule F V) ≤ Fintype.card I := by
  classical
  let W := span F (Set.range g)
  let L := C.mkQ.comp W.subtype
  obtain ⟨J, u, hu, he, li⟩ := exists_linearIndependent' F (C.mkQ ∘ g)
  let _ := Fintype.ofInjective u hu
  have same : (span F (Set.range (g ∘ u))).map C.mkQ = W.map C.mkQ := by
    rw [map_span, ← Set.range_comp, show W = span F (Set.range g) from rfl, map_span,
      ← Set.range_comp]
    exact he
  refine ⟨J, inferInstance, u, hu, ?_, ?_⟩
  · have h := congrArg (Submodule.comap C.mkQ) same
    rw [comap_map_eq, comap_map_eq, ker_mkQ] at h
    rw [h]
    exact le_sup_left
  have ran : LinearMap.range L = W.map C.mkQ := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v.val, v.property, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have count : finrank F (LinearMap.range L) = Fintype.card J := by
    rw [ran, ← same, map_span, ← Set.range_comp]
    exact finrank_span_eq_card li
  let inc : (W ⊓ C : Submodule F V) →ₗ[F] LinearMap.ker L :=
    { toFun := fun v => ⟨⟨v.val, v.property.1⟩, by
        change C.mkQ v.val = 0
        exact (Submodule.Quotient.mk_eq_zero C).mpr v.property.2⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective inc := fun _ _ h =>
    Subtype.ext (congrArg (fun v : LinearMap.ker L => v.val.val) h)
  rw [← count]
  exact (Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hi) _).trans
    (L.finrank_range_add_finrank_ker.le.trans (finrank_range_le_card (R := F) g))

/-- The local price in Theorem 24. `L` contains the unchanged contributions
on each fibre. `C` is the sum of the permitted singleton cylinders. The
competing presentations are required to cover the given fibres, not all of W. -/
theorem local_price {Z : Type} (g : I → V) (C L : Submodule F V) (row : Z → V)
    (cost slack : ℕ) (given : ∀ z, row z ∈ L ⊔ span F (Set.range g))
    (near : ∀ (J : Type) [Fintype J] (u : J → I), Function.Injective u →
      (∀ z, row z ∈ L ⊔ (span F (Set.range (g ∘ u)) ⊔ C)) →
      Fintype.card I ≤ Fintype.card J + cost + slack) :
    finrank F (span F (Set.range g) ⊓ C : Submodule F V) ≤ cost + slack := by
  obtain ⟨J, inst, u, hu, cover, size⟩ := exchange_generators g C
  have := near J u hu (fun z => (sup_le_sup_left cover L) (given z))
  omega

#check exchange_generators
#print axioms exchange_generators
#check local_price
#print axioms local_price
end SliceCore.Block.Joint
