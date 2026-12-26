module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace PureWords

open Matrix

variable {F : Type*} [Field F] {n t : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- An off-diagonal pure presentation pays for the full block diagonal of commutators
once the two site indices are antisymmetrized. -/
theorem lower (A B : Fin n → Matrix W W F)
    (a b : Fin t → Fin n → F) (c d : Fin t → W → F)
    (hcomm : ∀ i j, i ≠ j → Commute (A i) (B j))
    (hsq : ∀ i, (A i * B i - B i * A i) ^ 2 = -1)
    (hpure : ∀ i j, i ≠ j → ∀ u v, (A i * B j) u v =
      ∑ l : Fin t, a l i * b l j * c l u * d l v) :
    n * Fintype.card W ≤ 2 * t + 2 * Fintype.card W := by
  let C i := A i * B i - B i * A i
  have hC : C ^ 2 = -1 := funext hsq
  have hinv : blockDiagonal C * (-blockDiagonal C) = 1 := by
    rw [Matrix.mul_neg, ← sq, ← blockDiagonal_pow, hC, blockDiagonal_neg,
      blockDiagonal_one, neg_neg]
  -- Pure words give two factorizations through Fin t, one for each site order.
  let L (p : Fin t → Fin n → F) : Matrix (W × Fin n) (Fin t) F :=
    of fun x l => p l x.2 * c l x.1
  let R (p : Fin t → Fin n → F) : Matrix (Fin t) (W × Fin n) F :=
    of fun l x => p l x.2 * d l x.1
  have hswap (i j : Fin n) (u v : W) :
      (L b * R a) (u, i) (v, j) = (L a * R b) (u, j) (v, i) := by
    simp only [Matrix.mul_apply, L, R, of_apply]
    apply Finset.sum_congr rfl
    intro l _
    ac_rfl
  have hoff (i j : Fin n) (h : i ≠ j) (u v : W) :
      (L a * R b) (u, i) (v, j) = (A i * B j) u v := by
    rw [hpure i j h]
    simp only [Matrix.mul_apply, L, R, of_apply]
    apply Finset.sum_congr rfl
    intro l _
    ac_rfl
  -- Stacking the site matrices gives two more factorizations through W.
  let U (P : Fin n → Matrix W W F) : Matrix (W × Fin n) W F :=
    of fun x w => P x.2 x.1 w
  let V (P : Fin n → Matrix W W F) : Matrix W (W × Fin n) F :=
    of fun w x => P x.2 w x.1
  have hblock (P Q : Fin n → Matrix W W F) (i j : Fin n) (u v : W) :
      (U P * V Q) (u, i) (v, j) = (P i * Q j) u v := rfl
  let X := fromCols (fromCols (L b) (-(L a))) (fromCols (U A) (-(U B)))
  let Y := fromRows (fromRows (R a) (R b)) (fromRows (V B) (V A))
  have hfactor : X * Y = blockDiagonal C := by
    simp only [X, Y, fromCols_mul_fromRows, Matrix.neg_mul, ← sub_eq_add_neg]
    ext ⟨u, i⟩ ⟨v, j⟩
    rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, hswap, hblock, hblock]
    by_cases h : i = j
    · subst j
      rw [sub_self, zero_add, blockDiagonal_apply_eq]
      rfl
    · have hji : j ≠ i := Ne.symm h
      rw [blockDiagonal_apply_ne _ _ _ h, hoff j i hji, hoff i j h,
        (hcomm j i hji).eq, ← neg_sub ((A i * B j) u v), neg_add_cancel]
  calc
    n * Fintype.card W = (1 : Matrix (W × Fin n) (W × Fin n) F).rank := by
      rw [rank_one, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    _ ≤ (blockDiagonal C).rank := hinv ▸ rank_mul_le_left (blockDiagonal C) (-blockDiagonal C)
    _ = (X * Y).rank := by rw [hfactor]
    _ ≤ X.rank := rank_mul_le_left X Y
    _ ≤ Fintype.card ((Fin t ⊕ Fin t) ⊕ (W ⊕ W)) := rank_le_card_width X
    _ = 2 * t + 2 * Fintype.card W := by simp only [Fintype.card_sum, Fintype.card_fin, two_mul]

end PureWords
