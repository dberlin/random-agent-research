module

public import Mathlib

@[expose] public section

namespace PachSelection

open Matrix

/-- A rank-one perturbation has affine determinant, even at a singular base matrix. -/
theorem det_rankOne_affine {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (x y : ι → R) (t : R) :
    (A + t • vecMulVec x y).det = A.det + t * ((A + vecMulVec x y).det - A.det) := by
  -- Border A so that the parameter occurs in a single row.
  let M (s : R) := fromBlocks (1 : Matrix Unit Unit R) (s • replicateRow Unit y)
    (-replicateCol Unit x) A
  let i : Unit ⊕ ι := Sum.inl ()
  let w : Unit ⊕ ι → R := Sum.elim (fun _ => 0) y
  have hrow (s : R) : M s = (M 0).updateRow i (M 0 i + s • w) := by
    ext a b
    rcases a with ⟨⟩ | a
    · rw [show Sum.inl () = i from rfl, updateRow_self]
      cases b <;> simp [M, i, w]
    · rw [updateRow_ne (show Sum.inr a ≠ i by simp [i])]
      cases b <;> rfl
  have hdet (s : R) : (A + s • vecMulVec x y).det =
      A.det + s * ((M 0).updateRow i w).det := by
    have hb (r : R) : (M r).det = (A + r • vecMulVec x y).det := by
      unfold M
      rw [det_fromBlocks_one₁₁, Matrix.neg_mul, sub_neg_eq_add,
        Matrix.mul_smul, vecMulVec_eq Unit]
    rw [← hb, hrow s, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, hb 0,
      zero_smul, add_zero]
  have h := hdet 1
  rw [one_smul, one_mul] at h
  rw [hdet t, h, add_sub_cancel_left]

end PachSelection
