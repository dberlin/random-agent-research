module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! The first-exit generating function and its bordered determinant, without a time bound. -/

@[expose] public section

namespace QuantumSpaceGap

open Matrix PowerSeries

noncomputable section

variable {ι : Type*} [DecidableEq ι] (P : Matrix ι ι ℝ) (a b : ι → ℝ)

/-- The transition block `I - X P`. -/
def exitPencil : Matrix ι ι (PowerSeries ℝ) :=
  1 - of fun i j => X * C (P i j)

/-- `none` indexes the initial row and exit column, with zero at their intersection. -/
def exitMatrix : Matrix (Option ι) (Option ι) (PowerSeries ℝ) :=
  of fun i j => match i, j with
    | none, none => 0
    | none, some k => C (a k)
    | some k, none => C (b k)
    | some k, some l => exitPencil P k l

variable [Fintype ι]

/-- The coefficient of degree `j` records first exit on step `j + 1`. -/
def exitSeries : PowerSeries ℝ :=
  PowerSeries.mk fun j => a ⬝ᵥ ((P ^ j) *ᵥ b)

@[simp] theorem coeff_exitSeries (j : ℕ) :
    coeff j (exitSeries P a b) = a ⬝ᵥ ((P ^ j) *ᵥ b) :=
  coeff_mk _ _

@[simp] theorem constantCoeff_det_exitPencil :
    constantCoeff (exitPencil P).det = 1 := by
  have h : constantCoeff.mapMatrix (exitPencil P) = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply, exitPencil, Matrix.one_apply, apply_ite]
  rw [RingHom.map_det, h, det_one]

/-- Solve `(I - X P) V = b` coefficient by coefficient. -/
private def exitColumn : Matrix ι Unit (PowerSeries ℝ) :=
  of fun i _ => PowerSeries.mk fun j => ((P ^ j) *ᵥ b) i

private theorem exitPencil_mul_column :
    exitPencil P * exitColumn P b = of (fun i (_ : Unit) => C (b i)) := by
  rw [exitPencil, Matrix.sub_mul, Matrix.one_mul]
  ext i u j
  simp only [Matrix.sub_apply, Matrix.mul_apply, exitColumn, of_apply, map_sub, map_sum,
    coeff_mk, mul_assoc]
  cases j with
  | zero => simp only [pow_zero, one_mulVec, coeff_zero_X_mul, Finset.sum_const_zero,
      sub_zero, coeff_zero_C]
  | succ j =>
    rw [pow_succ', ← mulVec_mulVec, coeff_succ_C]
    simp only [coeff_succ_X_mul, coeff_C_mul, coeff_mk, mulVec, dotProduct, sub_self]

/-- Column elimination uses only the equation `D V = B`, not an inverse over a field. -/
private theorem det_eliminate (D : Matrix ι ι (PowerSeries ℝ))
    (A : Matrix Unit ι (PowerSeries ℝ)) (B V : Matrix ι Unit (PowerSeries ℝ))
    (h : D * V = B) :
    (fromBlocks D B A 0).det = D.det * -(A * V) () () := by
  have hE : (fromBlocks 1 (-V) 0 1).det = 1 := by
    rw [det_fromBlocks_zero₂₁, det_one, det_one, one_mul]
  calc
    _ = (fromBlocks D B A 0 * fromBlocks 1 (-V) 0 1).det := by
      rw [det_mul, hE, mul_one]
    _ = _ := by
      simp only [fromBlocks_multiply, Matrix.mul_neg, Matrix.mul_zero, Matrix.mul_one,
        add_zero, h, neg_add_cancel, det_fromBlocks_zero₁₂]
      rw [det_unique (-(A * V))]
      rfl

/-- The border at `none` contributes a minus sign; the remaining factor has constant term one. -/
theorem det_exitMatrix :
    (exitMatrix P a b).det = (exitPencil P).det * -exitSeries P a b := by
  let A : Matrix Unit ι (PowerSeries ℝ) := of fun _ j => C (a j)
  let B : Matrix ι Unit (PowerSeries ℝ) := of fun i _ => C (b i)
  let e : Option ι ≃ ι ⊕ Unit := Equiv.optionEquivSumPUnit ι
  have h : reindex e e (exitMatrix P a b) = fromBlocks (exitPencil P) B A 0 := by
    ext i j
    cases i <;> cases j <;> rfl
  have hs : (A * exitColumn P b) () () = exitSeries P a b := by
    apply PowerSeries.ext
    intro j
    simp only [Matrix.mul_apply, A, exitColumn, of_apply, map_sum, coeff_C_mul,
      coeff_mk, coeff_exitSeries, dotProduct]
  rw [← det_reindex_self e, h, det_eliminate _ _ _ _ (exitPencil_mul_column P b), hs]

/-- The determinant detects a nonzero exit weight at some finite time, even for signed data. -/
theorem exitMatrix_det_ne_zero_iff :
    (exitMatrix P a b).det ≠ 0 ↔ ∃ j : ℕ, a ⬝ᵥ ((P ^ j) *ᵥ b) ≠ 0 := by
  have hd : (exitPencil P).det ≠ 0 := by
    intro h
    have := constantCoeff_det_exitPencil P
    rw [h, map_zero] at this
    exact zero_ne_one this
  rw [det_exitMatrix, mul_ne_zero_iff, and_iff_right hd, neg_ne_zero, Ne,
    ← forall_coeff_eq_zero, not_forall]
  simp only [coeff_exitSeries, ne_eq]

/-- Nonnegativity is needed only for the scalar exit weights, not the transition entries. -/
theorem exitMatrix_det_ne_zero_iff_exists_pos
    (h : ∀ j : ℕ, 0 ≤ a ⬝ᵥ ((P ^ j) *ᵥ b)) :
    (exitMatrix P a b).det ≠ 0 ↔ ∃ j : ℕ, 0 < a ⬝ᵥ ((P ^ j) *ᵥ b) := by
  rw [exitMatrix_det_ne_zero_iff]
  exact exists_congr fun j => (h j).lt_iff_ne'.symm

end

end QuantumSpaceGap
