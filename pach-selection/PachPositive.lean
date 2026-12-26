module

public import Mathlib

@[expose] public section

namespace PachSelection

noncomputable section
open Finset MvPolynomial Matrix Equiv
open scoped Matrix

variable {d : ℕ} {J σ : Type*} [Fintype J]

/-- Ordered tuples give the Cauchy–Binet expansion with multiplicity `d!`.
A repeated row contributes zero, so no injectivity restriction is needed. -/
theorem factorial_mul_det_rankOne_sum {R : Type*} [CommRing R]
    (u : J → R) (v : J → Fin d → R) :
    (d.factorial : R) * (Matrix.of fun i j => ∑ a, u a * (v a i * v a j)).det =
      ∑ f : Fin d → J, (∏ i, u (f i)) * (Matrix.of fun i => v (f i)).det ^ 2 := by
  classical
  let A := Matrix.of fun i j => ∑ a, u a * (v a i * v a j)
  let V := fun f : Fin d → J => Matrix.of fun i => v (f i)
  have expand : A.det = ∑ f : Fin d → J,
      (∏ i, u (f i)) * (V f).det * ∏ i, v (f i) i := by
    conv_lhs =>
      simp only [A, det_apply', of_apply, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← det_transpose (V f), det_apply', mul_sum, sum_mul]
    refine sum_congr rfl fun π _ => ?_
    simp only [V, transpose_apply, of_apply, prod_mul_distrib]
    ring
  have permute (τ : Perm (Fin d)) : A.det = ∑ f : Fin d → J,
      (∏ i, u (f i)) * (V f).det * (((Perm.sign τ : ℤ) : R) * ∏ i, v (f (τ i)) i) := by
    rw [expand]
    symm
    refine Fintype.sum_equiv (τ.symm.arrowCongr (Equiv.refl J)) _ _ fun f => ?_
    change _ = (∏ i, u (f (τ i))) * ((V f).submatrix τ id).det * ∏ i, v (f (τ i)) i
    rw [det_permute, Equiv.prod_comp τ (fun i => u (f i))]
    ring
  calc
    _ = ∑ _τ : Perm (Fin d), A.det := by
      simp [A, nsmul_eq_mul, Fintype.card_perm]
    _ = _ := by
      refine (sum_congr rfl fun τ _ => permute τ).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [← mul_sum, mul_assoc, sq]
      exact congrArg ((∏ i, u (f i)) * ·) (congrArg ((V f).det * ·) (det_apply' (V f)).symm)

/-- The polynomial expansion keeps the weights and labels separate from the squared
determinants. The labelling map need not be injective. -/
theorem factorial_mul_rankOnePencil (label : J → σ) (w : J → ℝ) (v : J → Fin d → ℝ) :
    C (d.factorial : ℝ) * (Matrix.of fun i j =>
      ∑ a, X (label a) * C (w a * (v a i * v a j))).det =
      ∑ f : Fin d → J, C ((Matrix.of fun i => v (f i)).det ^ 2) *
        ∏ i, C (w (f i)) * X (label (f i)) := by
  apply MvPolynomial.funext
  intro z
  rw [map_mul, eval_C, RingHom.map_det]
  trans (d.factorial : ℝ) * (Matrix.of fun i j =>
    ∑ a, w a * z (label a) * (v a i * v a j)).det
  · congr 2
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, map_sum, map_mul, eval_X, eval_C]
    exact sum_congr rfl fun _ _ => by ring
  · rw [factorial_mul_det_rankOne_sum]
    simp only [map_sum, map_mul, map_prod, eval_X, eval_C]
    exact sum_congr rfl fun _ _ => mul_comm _ _

theorem rankOnePencil_coeff_nonneg (label : J → σ) (w : J → ℝ) (v : J → Fin d → ℝ)
    (hw : ∀ a, 0 ≤ w a) (m : σ →₀ ℕ) :
    0 ≤ (Matrix.of fun i j =>
      ∑ a, X (label a) * C (w a * (v a i * v a j))).det.coeff m := by
  classical
  apply nonneg_of_mul_nonneg_right _ (show 0 < (d.factorial : ℝ) by positivity)
  rw [← coeff_C_mul, factorial_mul_rankOnePencil, coeff_sum]
  refine sum_nonneg fun f _ => ?_
  rw [coeff_C_mul]
  refine mul_nonneg (sq_nonneg _) ?_
  simp only [C_mul_X_eq_monomial, ← monomial_sum_prod, coeff_monomial]
  split
  · exact prod_nonneg fun i _ => hw (f i)
  · exact le_rfl


end
end PachSelection
