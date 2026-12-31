module

public import PachRayDensity
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Matrix Finset Real
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma det_le_exp_trace {M : Matrix κ κ ℝ} (hm : M.PosSemidef) :
    M.det ≤ exp (M.trace-Fintype.card κ) := by
  rw [hm.isHermitian.det_eq_prod_eigenvalues,hm.isHermitian.trace_eq_sum_eigenvalues]
  change (∏ i, hm.isHermitian.eigenvalues i) ≤ exp ((∑ i, hm.isHermitian.eigenvalues i)-Fintype.card κ)
  calc
    _ ≤ ∏ i, exp (hm.isHermitian.eigenvalues i - 1) := by
      apply prod_le_prod₀ (fun i _ => hm.eigenvalues_nonneg i)
      intro i _
      linarith only [Real.add_one_le_exp (hm.isHermitian.eigenvalues i - 1)]
    _ = _ := by rw [← exp_sum,sum_sub_distrib]; simp

/-- The tangent-plane determinant comparison at an arbitrary precision
matrix. `A` is its inverse covariance, so it suffices to compare traces
after whitening by any covariance square root. -/
theorem determinant_tangent {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}
    (hp : Positive I A) {B C : Matrix (↥I) (↥I) ℝ} (hb : B * block I A = 1) (hc : C.PosSemidef) :
    C.det ≤ B.det * exp ((block I A*C).trace-Fintype.card (↥I)) := by
  obtain ⟨D,hd,hD⟩ := block_factor hp
  have h := det_le_exp_trace (hc.conjTranspose_mul_mul_same D)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,det_mul,det_mul,det_transpose,
    trace_mul_cycle,hD] at h
  have hh := congrArg Matrix.det hb
  rw [det_mul,det_one,← hD,det_mul,det_transpose] at hh
  apply le_of_mul_le_mul_left _ (mul_self_pos.mpr hd)
  rw [← mul_assoc,show D.det*D.det*B.det = 1 by rw [mul_comm,hh],one_mul]
  linarith only [h]

lemma determinant_regular {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}
    (hp : Positive I A) {B C : Matrix (↥I) (↥I) ℝ} (hb : B * block I A = 1) (hc : C.PosSemidef)
    (ha : ∀ i j : ↥I, i ≠ j → A i.val j.val ≤ 0)
    (hd : ∀ i, C i i = B i i) (he : ∀ i j, B i j ≤ C i j) : C.det ≤ B.det := by
  have ht : (block I A*C).trace ≤ (block I A*B).trace := by
    apply sum_le_sum
    intro i _
    change (block I A*C) i i ≤ (block I A*B) i i
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply sum_le_sum
    intro j _
    by_cases hij : i = j
    · subst j; rw [hd]
    · exact mul_le_mul_of_nonpos_left (he j i) (ha i j hij)
  rw [trace_mul_comm _ B,hb,trace_one] at ht
  have hB : 0 ≤ B.det := by
    rw [← Matrix.inv_eq_left_inv hb]
    exact (block_posDef hp).inv.det_pos.le
  refine (determinant_tangent hp hb hc).trans ?_
  exact mul_le_of_le_one_right hB (exp_le_one_iff.mpr (sub_nonpos.mpr ht))

end PachSelection.Orthant
