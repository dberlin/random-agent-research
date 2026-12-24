module

public import Relations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

@[expose] public section
noncomputable section
namespace SliceCore
open Classical MvPolynomial

variable {V F : Type} [Fintype V] [Field F]

private theorem independent_rows {R B D : Type} [CommRing R] [IsDomain R]
    [Fintype B] [Fintype D] (A : B → V → R) (r : D → V → R)
    (recover : ∀ a : D → R, (∀ c, (∑ i, a i • r i) ⬝ᵥ A c = 0) → ∀ j, a j = 0) :
    Fintype.card D ≤ Fintype.card B := by
  have li : LinearIndependent R (fun i c => r i ⬝ᵥ A c) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply recover a
    intro c
    simpa only [sum_dotProduct, smul_dotProduct, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] using congrFun ha c
  simpa only [Module.finrank_pi] using li.fintype_card_le_finrank

theorem row_bound {σ B : Type} [Fintype B] (A : B → V → MvPolynomial σ F)
    (W : Submodule F (V → F))
    (h : ∀ p : V → MvPolynomial σ F, (∀ c, p ⬝ᵥ A c = 0) →
      ∀ y ∈ W, p ⬝ᵥ constVec σ y = 0) : Module.finrank F W ≤ Fintype.card B := by
  let b := Module.finBasis F W
  choose g hg using fun i => (b.coord i).exists_extend
  let r (i : Fin (Module.finrank F W)) := constVec σ (fun v => g i (Pi.basisFun F V v))
  have dual (i j : Fin (Module.finrank F W)) :
      r i ⬝ᵥ constVec σ (b j).val = if j = i then 1 else 0 := by
    have e := congrArg (g i) ((Pi.basisFun F V).sum_repr (b j).val)
    simp only [map_sum, map_smul, smul_eq_mul, Pi.basisFun_repr] at e
    have coord : g i (b j).val = b.coord i (b j) := DFunLike.congr_fun (hg i) (b j)
    rw [coord] at e
    simpa [r, constVec, dotProduct, Module.Basis.coord_apply, Finsupp.single_apply,
      mul_comm] using congrArg (C : F →+* MvPolynomial σ F) e
  rw [← Fintype.card_fin (Module.finrank F W)]
  apply independent_rows A r
  intro a ha j
  have zero := h _ ha _ (b j).property
  simpa only [sum_dotProduct, smul_dotProduct, dual, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using zero

theorem excess_relation {R B : Type} [CommRing R] [IsDomain R] [Fintype B]
    (A : B → V → R) (S : Finset V) (lt : Fintype.card B < S.card) :
    ∃ p : V → R, (∀ c, p ⬝ᵥ A c = 0) ∧ ∃ u ∈ S, p u ≠ 0 := by
  by_contra no
  apply lt.not_ge
  rw [← Fintype.card_coe]
  apply independent_rows A (fun i : S => Pi.single i.val 1)
  intro a ha j
  by_contra ne
  apply no
  refine ⟨_, ha, j.val, j.property, ?_⟩
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simpa using ne
  · intro i _ hij
    simp [Pi.single_eq_of_ne (show j.val ≠ i.val from fun e => hij (Subtype.ext e.symm))]
  · simp

#print axioms row_bound
#print axioms excess_relation
end SliceCore
