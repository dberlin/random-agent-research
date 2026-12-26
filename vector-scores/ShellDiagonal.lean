module

public import VectorPacking

@[expose] public section

namespace VectorScores

open Finset

variable {ℓ r : ℕ}

/-- The word used as a mode for a subset of the coordinate set. -/
def shellWord (U : Finset (Fin ℓ)) : BitWord ℓ := fun i => decide (i ∈ U)

/-- Distinct words agreeing outside `U \ V` have XOR inside the first ball
and strictly outside the second. -/
theorem shell_ballMode_ne {U V : Finset (Fin ℓ)} (hU : U.card = r) (hV : V.card = r)
    {x y : BitWord ℓ} (hne : x ≠ y) (hfix : ∀ i ∉ U \ V, x i = y i) :
    ballMode r (shellWord U) x y ≠ ballMode r (shellWord V) x y := by
  have hin : hammingDist (wordXor x y) (shellWord U) ≤ r := by
    rw [← hU]
    apply card_le_card
    intro i hi
    by_contra hu
    have he := hfix i (fun h => hu (mem_sdiff.mp h).1)
    exact (mem_filter.mp hi).2 (by simp [wordXor, shellWord, he, hu])
  have hout : r < hammingDist (wordXor x y) (shellWord V) := by
    rw [← hV]
    apply card_lt_card
    constructor
    · intro i hi
      have he := hfix i (fun h => (mem_sdiff.mp h).2 hi)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp [wordXor, shellWord, he, hi]
    · intro hsub
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      have hv : i ∉ V := (mem_sdiff.mp (not_not.mp (mt (hfix i) hi))).2
      apply hv
      apply hsub
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases hx : x i <;> cases hy : y i <;> simp [wordXor, shellWord, hv, hx, hy] at hi ⊢
  simp [ballMode, hin, hout.not_ge]

/-- Theorem 7, diagonal restriction. Each common assignment off `U \ V`
contributes at most `M.rank` nonzero diagonal entries, also when `U = V`. -/
theorem shell_diagonal_bound {U V : Finset (Fin ℓ)} (hU : U.card = r) (hV : V.card = r)
    (M : Matrix (BitWord ℓ) (BitWord ℓ) (ZMod 2))
    (hzero : ∀ x y, ballMode r (shellWord U) x y ≠ ballMode r (shellWord V) x y → M x y = 0) :
    (univ.filter fun x => M x x ≠ 0).card ≤ M.rank * 2 ^ (ℓ - (U \ V).card) := by
  let outside : BitWord ℓ → (↥((U \ V)ᶜ) → Bool) := fun x i => x i
  have hc : (univ : Finset (↥((U \ V)ᶜ) → Bool)).card = 2 ^ (ℓ - (U \ V).card) := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, card_compl,
      Fintype.card_fin]
  rw [← hc]
  refine card_le_mul_card_image_of_maps_to (f := outside) (fun _ _ => mem_univ _) _ ?_
  intro b _
  let S := (univ.filter fun x => M x x ≠ 0).filter fun x => outside x = b
  have fixed (x : S) : outside x = b := (mem_filter.mp x.property).2
  let idx : S → BitWord ℓ := Subtype.val
  have hid : M.submatrix idx idx = 1 := by
    ext x y
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    split_ifs with he
    · subst y
      have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact hone _ (mem_filter.mp (mem_filter.mp x.property).1).2
    · apply hzero
      apply shell_ballMode_ne hU hV (fun h => he (Subtype.ext h))
      intro i hi
      exact congrFun ((fixed x).trans (fixed y).symm) ⟨i, mem_compl.mpr hi⟩
  have hle := M.rank_submatrix_le idx idx
  rw [hid, Matrix.rank_one, Fintype.card_coe] at hle
  exact hle

end VectorScores
