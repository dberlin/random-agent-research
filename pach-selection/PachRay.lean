module

public import Mathlib

/-! # A common positive combination for nearby recombinations of anchor rows -/

open Matrix

public section

namespace PachSelection

variable {ι κ : Type*} [Fintype ι]

/-- The missing diagonal term makes the column estimate strict even for closed boxes. -/
theorem columnSum_lt_half {E : Matrix ι ι ℝ} (hdiag : ∀ i, E i i = 0)
    (hentry : ∀ i j, i ≠ j → |E i j| ≤ 1 / (2 * (Fintype.card ι : ℝ))) (j : ι) :
    ∑ i, |E i j| < 1 / 2 := by
  have : Nonempty ι := ⟨j⟩
  have hd : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj : |E j j| < 1 / (2 * (Fintype.card ι : ℝ)) := by
    rw [hdiag, abs_zero]
    positivity
  calc
    ∑ i, |E i j| < ∑ _i : ι, 1 / (2 * (Fintype.card ι : ℝ)) := by
      refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ _, hj⟩
      obtain rfl | h := eq_or_ne i j
      · exact hj.le
      · exact hentry i j h
    _ = 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp

private theorem norm_vecMul_lt_half {E : Matrix ι ι ℝ}
    (hcol : ∀ j, ∑ i, |E i j| < 1 / 2) {x : ι → ℝ} (hx : x ≠ 0) :
    ‖x ᵥ* E‖ < ‖x‖ / 2 := by
  have hx' := norm_pos_iff.mpr hx
  refine (pi_norm_lt_iff (by positivity)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  change |∑ i, x i * E i j| < _
  calc
    |∑ i, x i * E i j| ≤ ∑ i, |x i * E i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖x‖ * |E i j| := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (abs_nonneg _)
    _ = ‖x‖ * ∑ i, |E i j| := (Finset.mul_sum ..).symm
    _ < ‖x‖ * (1 / 2) := mul_lt_mul_of_pos_left (hcol j) hx'
    _ = ‖x‖ / 2 := by ring

variable [DecidableEq ι]

/-- A nonzero row vector cannot be cancelled by its error term. -/
theorem isUnit_one_add_of_columnSum {E : Matrix ι ι ℝ}
    (hcol : ∀ j, ∑ i, |E i j| < 1 / 2) : IsUnit (1 + E) := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  change Function.Injective (1 + E).vecMulLinear
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  by_contra hne
  have h := norm_vecMul_lt_half hcol hne
  rw [Matrix.vecMulLinear_apply, Matrix.vecMul_add, Matrix.vecMul_one] at hx
  rw [eq_neg_of_add_eq_zero_right hx, norm_neg] at h
  linarith [norm_nonneg x]

variable [Nonempty ι]

/-- Solve the left system with right side all ones. The solution has positive entries:
its error from one has sup norm strictly below one. -/
theorem exists_positive_vecMul_one_add {E : Matrix ι ι ℝ}
    (hcol : ∀ j, ∑ i, |E i j| < 1 / 2) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ x ᵥ* (1 + E) = 1 := by
  obtain ⟨x, hx⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr
    (isUnit_one_add_of_columnSum hcol) 1
  refine ⟨x, ?_, hx⟩
  change x ᵥ* (1 + E) = 1 at hx
  have hne : x ≠ 0 := by
    rintro rfl
    rw [Matrix.zero_vecMul] at hx
    exact zero_ne_one hx
  rw [Matrix.vecMul_add, Matrix.vecMul_one] at hx
  have h := norm_sub_le (1 : ι → ℝ) (x ᵥ* E)
  rw [← eq_sub_of_add_eq hx, norm_one] at h
  have hlt : ‖x ᵥ* E‖ < 1 := by linarith [norm_vecMul_lt_half hcol hne]
  intro i
  have hi := (norm_le_pi_norm (x ᵥ* E) i).trans_lt hlt
  rw [Real.norm_eq_abs] at hi
  have heq := congrFun hx i
  rw [Pi.add_apply, Pi.one_apply] at heq
  linarith [(abs_lt.mp hi).2]

/-- The target is the sum of the anchor rows, independent of the perturbation. -/
theorem positive_vecMul_recombination (D : Matrix ι κ ℝ) {E : Matrix ι ι ℝ}
    (hdiag : ∀ i, E i i = 0)
    (hentry : ∀ i j, i ≠ j → |E i j| ≤ 1 / (2 * (Fintype.card ι : ℝ))) :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ x ᵥ* ((1 + E) * D) = 1 ᵥ* D := by
  obtain ⟨x, hx, heq⟩ := exists_positive_vecMul_one_add (columnSum_lt_half hdiag hentry)
  exact ⟨x, hx, by rw [← Matrix.vecMul_vecMul, heq]⟩

omit [DecidableEq ι] in
/-- Each selected row can be rescaled independently by a positive factor. The *original*
rows of every recombination still represent the same nonzero vector with positive weights. -/
theorem commonPositiveRay {τ : Type*} (D : Matrix ι κ ℝ) (hD : LinearIndependent ℝ D.row)
    (R : τ → Matrix ι κ ℝ)
    (hR : ∀ t i, ∃ (s : ℝ) (e : ι → ℝ), 0 < s ∧ e i = 0 ∧
      (∀ j, i ≠ j → |e j| ≤ 1 / (2 * (Fintype.card ι : ℝ))) ∧
      s • R t i = D i + e ᵥ* D) :
    (1 : ι → ℝ) ᵥ* D ≠ 0 ∧
      ∀ t, ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ x ᵥ* R t = 1 ᵥ* D := by
  classical
  constructor
  · intro h
    exact one_ne_zero (Matrix.vecMul_injective_iff.mpr hD (h.trans (Matrix.zero_vecMul D).symm))
  intro t
  choose s e hs hdiag hentry hrow using hR t
  let E : Matrix ι ι ℝ := Matrix.of e
  obtain ⟨x, hx, heq⟩ := positive_vecMul_recombination D (E := E) hdiag hentry
  refine ⟨fun i => x i * s i, fun i => mul_pos (hx i) (hs i), ?_⟩
  refine Eq.trans ?_ heq
  rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum, Matrix.add_mul, Matrix.one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, hrow]
  rfl

end PachSelection
