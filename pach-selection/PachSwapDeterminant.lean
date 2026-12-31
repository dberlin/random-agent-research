module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Matrix Finset
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Eliminate the unit coordinate without reordering indices: a single
rank-one row operation and its transpose have determinant one. -/
def pivot (A : Matrix κ κ ℝ) (p : κ) :=
  (1 : Matrix κ κ ℝ) + replicateCol Unit (fun i => if i = p then 0 else -A i p) *
    replicateRow Unit (fun i => if i = p then (1:ℝ) else 0)

lemma pivot_det (A : Matrix κ κ ℝ) (p : κ) : (pivot A p).det = 1 := by
  rw [pivot,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,ite_mul]
  exact sum_eq_zero fun i _ => by by_cases h : i = p <;> simp [h]

lemma pivot_left (A B : Matrix κ κ ℝ) (p i j : κ) :
    (pivot A p*B) i j = B i j + (if i = p then 0 else -A i p)*B p j := by
  rw [pivot,Matrix.add_mul,Matrix.one_mul,Matrix.add_apply,Matrix.mul_apply]
  simp [Matrix.mul_apply,replicateCol,replicateRow,mul_ite,ite_mul]

lemma pivot_entry {A : Matrix κ κ ℝ} (p : κ) (hp : A p p = 1) (hs : ∀ i, A i p = A p i) (i j : κ) :
    (pivot A p*A*(pivot A p)ᵀ) i j =
      if i = p then (if j = p then 1 else 0) else if j = p then 0 else A i j-A i p*A j p := by
  change (pivot A p*A*(pivot A p)ᵀ)ᵀ j i = _
  rw [transpose_mul,transpose_transpose,pivot_left,transpose_apply,
    transpose_apply,pivot_left,pivot_left]
  by_cases hi : i = p
  · subst i; by_cases hj : j = p
    · subst j; simp [hp]
    · simp [hp,hj,hs j]
  · by_cases hj : j = p
    · subst j; simp [hi,hp]
    · simp only [ite_eq_right hi,ite_eq_right hj,hs j,hp]
      ring

lemma det_eq_of_pivot {A B : Matrix κ κ ℝ} (p : κ) (ha : A p p = 1) (hb : B p p = 1)
    (hA : ∀ i, A i p = A p i) (hB : ∀ i, B i p = B p i)
    (he : ∀ i j, i ≠ p → j ≠ p → A i j-A i p*A j p = B i j-B i p*B j p) : A.det = B.det := by
  have h : pivot A p*A*(pivot A p)ᵀ = pivot B p*B*(pivot B p)ᵀ := by
    ext i j
    rw [pivot_entry p ha hA,pivot_entry p hb hB]
    by_cases hi : i = p
    · rw [ite_eq_left hi,ite_eq_left hi]
    rw [ite_eq_right hi,ite_eq_right hi]
    by_cases hj : j = p
    · rw [ite_eq_left hj,ite_eq_left hj]
    rw [ite_eq_right hj,ite_eq_right hj,he i j hi hj]
  simpa only [det_mul,det_transpose,pivot_det,one_mul,mul_one] using congrArg Matrix.det h

end PachSelection.Orthant
