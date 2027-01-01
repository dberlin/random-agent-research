module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.GramLift
open Matrix Finset Real
open scoped MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B S : Matrix ι ι ℝ}

/-- A unit-diagonal PSD matrix has determinant at most one, including
singular matrices. -/
lemma det_unit (h : B.PosSemidef) (hd : ∀ i, B i i = 1) : B.det ≤ 1 := by
  let spec := h.isHermitian.eigenvalues
  have ht : (∑ i, spec i) = (Fintype.card ι : ℝ) := by
    rw [show (∑ i, spec i) = B.trace from h.isHermitian.trace_eq_sum_eigenvalues.symm]
    simp [Matrix.trace,hd]
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  calc
    _ ≤ ∏ i, exp (spec i-1) := prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i)
      (fun i _ => by simpa only [sub_add_cancel] using Real.add_one_le_exp (spec i-1))
    _ = 1 := by rw [← Real.exp_sum,sum_sub_distrib,ht]; simp

/-- Diagonal normalization of the determinant bound. -/
lemma det_diagonal_bound (h : B.PosSemidef) (hd : ∀ i, 0 < B i i) : B.det ≤ ∏ i, B i i := by
  let d i := (√(B i i))⁻¹
  let D := diagonal d
  have hD : Dᴴ = D := by simp [D]
  have hp : (D * B * D).PosSemidef := by
    have h' := h.conjTranspose_mul_mul_same D
    rwa [hD] at h'
  have hu (i : ι) : (D * B * D) i i = 1 := by
    rw [show D = diagonal d from rfl,Matrix.mul_diagonal,Matrix.diagonal_mul]
    unfold d
    rw [mul_comm (√(B i i))⁻¹,mul_assoc,← sq,inv_pow,Real.sq_sqrt (hd i).le,
      mul_inv_cancel₀ (hd i).ne']
  have ht := det_unit hp hu
  rw [det_mul,det_mul,mul_comm D.det B.det,mul_assoc,← sq] at ht
  have he : D.det^2 = (∏ i, B i i)⁻¹ := by
    rw [show D = diagonal d from rfl,det_diagonal,← prod_pow,← prod_inv_distrib]
    exact prod_congr rfl fun i _ => by rw [show d i = (√(B i i))⁻¹ from rfl,
      inv_pow,Real.sq_sqrt (hd i).le]
  rw [he,← div_eq_mul_inv] at ht
  exact (div_le_one (prod_pos fun i _ => hd i)).mp ht

lemma psd_cross (h : B.PosSemidef) (i j : ι) : B i j ≤ √(B i i) * √(B j j) := by
  obtain ⟨V,hV⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  have he (k l : ι) : B k l = ∑ a, V a k * V a l := by
    rw [hV,star_eq_conjTranspose,Matrix.mul_apply]
    simp
  have hs (k : ι) : B k k = ∑ a, (V a k)^2 := by simp only [he,sq]
  apply le_of_sq_le_sq _ (by positivity)
  have hd (k : ι) : 0 ≤ B k k := by rw [hs]; exact sum_nonneg fun _ _ => sq_nonneg _
  rw [mul_pow,Real.sq_sqrt (hd i),Real.sq_sqrt (hd j),hs i,hs j,he i j]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- Simultaneously enlarge the trial lengths for all modes in `S`.
Only the signs of the off-diagonal entries of `A` enter the comparison. -/
theorem lift (hA : ∀ i j, i ≠ j → A i j ≤ 0) (hS : S.PosSemidef)
    {t : ι → ℝ} (ht : ∀ i, 1 ≤ t i) :
    ∃ u : ι → ℝ, (∀ i, t i ≤ u i) ∧
      u ⬝ᵥ A *ᵥ u ≤ t ⬝ᵥ A *ᵥ t + (A * S).trace ∧
      (diagonal (fun i => t i ^ 2) + S).det ≤ ∏ i, (u i)^2 := by
  let u i := √(t i^2 + S i i)
  have hdiag (i : ι) : 0 ≤ S i i := by
    have h := hS.dotProduct_mulVec_nonneg (Pi.single i 1)
    simpa [star_trivial] using h
  have hd (i : ι) : 0 < t i^2 + S i i := add_pos_of_pos_of_nonneg
    (sq_pos_of_pos (zero_lt_one.trans_le (ht i))) (hdiag i)
  have hu (i : ι) : u i^2 = t i^2 + S i i := Real.sq_sqrt (hd i).le
  have hs (i j : ι) : S j i = S i j := by
    have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hS.isHermitian.eq
    simpa using h
  have hv : (vecMulVec t t).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star t
  have hc (i j : ι) : t i*t j + S i j ≤ u i*u j := by
    simpa only [Matrix.add_apply,vecMulVec_apply,← sq] using psd_cross (hv.add hS) i j
  have he (i j : ι) : u i * (A i j * u j) ≤ t i * (A i j * t j) + A i j * S j i := by
    by_cases h : i = j
    · subst j
      linarith only [congrArg (fun x => A i i*x) (hu i)]
    · rw [hs i j]
      linarith only [mul_le_mul_of_nonpos_left (hc i j) (hA i j h)]
  refine ⟨u,fun i => (Real.le_sqrt (zero_le_one.trans (ht i)) (hd i).le).mpr
    (le_add_of_nonneg_right (hdiag i)),?_,?_⟩
  · simp only [dotProduct,Matrix.mulVec,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => he i j
  · have h : (diagonal (fun i => t i^2)).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => sq_nonneg (t i))
    have h' (i : ι) : (diagonal (fun i => t i^2) + S) i i = t i^2 + S i i := by simp
    exact (det_diagonal_bound (h.add hS) (fun i => (hd i).trans_eq (h' i).symm)).trans_eq
      (prod_congr rfl fun i _ => (h' i).trans (hu i).symm)

end PachSelection.GramLift
