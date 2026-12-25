module

public import JointPencil
public import SharedSpace

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel
open Classical Module Submodule

variable {k F X I J : Type} [Field k] [Field F] [Fintype I] [Fintype X]

/-- Extending a space of vectors preserves its exact dimension. -/
theorem finrank_extendSpace (f : k →+* F) (U : Submodule k (I → k)) :
    finrank F (extendSpace f U) = finrank k U := by
  refine le_antisymm (extension_dimension f U) ?_
  let b := finBasis k U
  let M := Matrix.of fun i j => (b j).val i
  have dim : M.rank = finrank k U := by
    rw [Matrix.rank_eq_finrank_span_cols]
    change finrank k (span k (Set.range (U.subtype ∘ b))) = _
    rw [Set.range_comp, ← map_span, Basis.span_eq, Submodule.map_top, range_subtype]
  rw [← dim, ← Paired.rank_extension f M, Matrix.rank_eq_finrank_span_cols]
  apply finrank_mono
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact subset_span (s := Set.range fun v : U => fun i => f (v.val i)) ⟨b j,rfl⟩

/-- A price bound over any extension already holds over the base field. -/
theorem price_of_extension (f : k →+* F) (A : J → Matrix X I k) (e : ℕ)
    (h : Price (fun j => ((A j).map f).mulVecLin) e) :
    Price (fun j => (A j).mulVecLin) e := by
  intro U B sub
  rw [← finrank_extendSpace f U, ← finrank_extendSpace f B]
  apply h
  intro j
  rw [extendSpace, map_span]
  apply span_le.mpr
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  apply subset_span (s := Set.range fun w : B => fun x => f (w.val x))
  refine ⟨⟨_,sub j ⟨v.val,v.property,rfl⟩⟩, ?_⟩
  funext x
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.map_apply, dotProduct, map_sum, map_mul]

variable (σ : Type)
local notation "K" => FractionRing (MvPolynomial σ k)

/-- The entire one-sided price predicate is unchanged by adjoining indeterminates. -/
theorem pencil_price_iff (A : J → Matrix X I k) (e : ℕ) :
    Price (fun j => ((A j).map (algebraMap k K)).mulVecLin) e ↔
      Price (fun j => (A j).mulVecLin) e := by
  let : LinearOrder σ := linearOrderOfSTO (Function.swap WellOrderingRel)
  let : WellFoundedGT σ := WellOrderingRel.isWellOrder.wf
  exact ⟨price_of_extension _ A e, pencil_price MonomialOrder.lex A e⟩

omit [Fintype X] in
private theorem price_lower {L : Type} [Field L] (T : J → (I → L) →ₗ[L] (X → L))
    (e : ℕ) (h : Price T e) : Fintype.card I ≤ ncRank T + e := by
  obtain ⟨U,B,sub,eq⟩ := (ncRank_min T).1
  have le := h U B sub
  rw [finrank_pi] at eq
  omega

omit [Fintype X] in
private theorem price_upper {L : Type} [Field L] (T : J → (I → L) →ₗ[L] (X → L)) :
    ncRank T ≤ Fintype.card I :=
  (ncRank_min T).2 ⟨⊥,⊥,fun _ => by simp,by simp⟩

theorem pencil_ncRank (A : J → Matrix X I k) :
    ncRank (fun j => ((A j).map (algebraMap k K)).mulVecLin) =
      ncRank (fun j => (A j).mulVecLin) := by
  let S := fun j => ((A j).map (algebraMap k K)).mulVecLin
  let T := fun j => (A j).mulVecLin
  have h := price_lower S _ ((pencil_price_iff σ A _).mpr (ncRank_price T))
  have g := price_lower T _ ((pencil_price_iff σ A _).mp (ncRank_price S))
  rw [finrank_pi] at h g
  change ncRank S = ncRank T
  have := price_upper S
  have := price_upper T
  omega

#check finrank_extendSpace
#print axioms finrank_extendSpace
#check price_of_extension
#print axioms price_of_extension
#check pencil_price_iff
#print axioms pencil_price_iff
#check pencil_ncRank
#print axioms pencil_ncRank
end SliceCore.Block.JointKernel
