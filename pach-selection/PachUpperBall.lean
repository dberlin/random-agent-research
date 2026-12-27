module

public import PachRate

@[expose] public section

namespace PachSelection

open Matrix Finset Real

variable {k : ℕ}

private noncomputable def scaledAugment (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (s : ℝ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i => Fin.cons s (fun j : Fin k => z i j)

/-- Homogeneous coordinates, with the affine coordinate first. -/
noncomputable def ballAugment (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℝ :=
  Matrix.of fun i => Fin.cons (1 : ℝ) (fun j : Fin k => z i j)

@[simp] theorem ballAugment_zero (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (i) :
    ballAugment z i 0 = 1 := rfl

@[simp] theorem ballAugment_succ (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (i) (j : Fin k) :
    ballAugment z i j.succ = z i j := rfl

theorem ballAugment_det_sub (z : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (p : EuclideanSpace ℝ (Fin k)) :
    (ballAugment (fun i => z i - p)).det = (ballAugment z).det := by
  let A (s : Finset (Fin k)) := ballAugment (fun i => WithLp.toLp 2
    (fun j => if j ∈ s then z i j - p j else z i j))
  have h (s : Finset (Fin k)) : (A s).det = (ballAugment z).det := by
    induction s using Finset.induction_on with
    | empty => simp [A]
    | @insert j s hj ih =>
      have he : A (insert j s) = (A s).updateCol j.succ
          (fun i => A s i j.succ + (-p j) • A s i 0) := by
        ext i l
        cases l using Fin.cases with
        | zero => simp [A, Ne.symm (Fin.succ_ne_zero j)]
        | succ l =>
          by_cases hl : l = j
          · subst l; simp [A, hj, sub_eq_add_neg]
          · simp [A, hl]
      rw [he, det_updateCol_add_smul_self _ (Fin.succ_ne_zero _), ih]
  convert h univ using 2
  ext i j
  cases j using Fin.cases <;> simp [A]

private theorem scaledAugment_det (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (s : ℝ) :
    (scaledAugment z s).det = s * (ballAugment z).det := by
  have he (a : ℝ) : scaledAugment z a = (ballAugment z).updateCol 0
      (a • (fun _ => (1 : ℝ))) := by
    ext i j
    cases j using Fin.cases <;> simp [scaledAugment]
  rw [he, det_updateCol_smul]
  congr 1
  congr 1
  ext i j
  cases j using Fin.cases <;> simp

theorem ballAugment_abs_det_neg (z : Fin (k+1) → EuclideanSpace ℝ (Fin k)) :
    |(ballAugment (fun i => -z i)).det| = |(ballAugment z).det| := by
  have he : ballAugment (fun i => -z i) = -scaledAugment z (-1) := by
    ext i j
    cases j using Fin.cases <;> simp [scaledAugment]
  rw [he, det_neg, scaledAugment_det, abs_mul, abs_pow]
  simp

/-- Hadamard for a common squared row bound, via AM–GM on the Gram spectrum. -/
private theorem gram_det_bound (A : Matrix (Fin (k+1)) (Fin (k+1)) ℝ) {b : ℝ}
    (h : ∀ i, ∑ j, (A i j)^2 ≤ b) : A.det ^ 2 ≤ b ^ (k+1) := by
  have hp := posSemidef_self_mul_conjTranspose A
  have ht : (A * Aᴴ).trace ≤ (↑(k+1 : ℕ) : ℝ) * b := by
    rw [trace]
    simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial]
    simpa [sq] using (sum_le_sum (s := univ) fun i _ => h i)
  have hd : (0 : ℝ) < ↑(k+1 : ℕ) := by positivity
  have hm := geom_mean_le_arith_mean univ (fun _ => 1) hp.isHermitian.eigenvalues
    (fun _ _ => zero_le_one) (by simpa using hd) (fun i _ => hp.eigenvalues_nonneg i)
  simp only [rpow_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hm
  have hdets : (A * Aᴴ).det = ∏ i, hp.isHermitian.eigenvalues i :=
    hp.isHermitian.det_eq_prod_eigenvalues
  have htr : (A * Aᴴ).trace = ∑ i, hp.isHermitian.eigenvalues i :=
    hp.isHermitian.trace_eq_sum_eigenvalues
  rw [← hdets, ← htr, det_mul, det_conjTranspose, star_trivial, ← sq] at hm
  have hb := hm.trans ((div_le_iff₀ hd).mpr (by rwa [mul_comm b]))
  have hh := pow_le_pow_left₀ (rpow_nonneg (sq_nonneg _) _) hb (k+1)
  rwa [rpow_inv_natCast_pow (sq_nonneg _) (Nat.succ_ne_zero k)] at hh

/-- Sharp determinant bound for `k+1` points in the closed Euclidean unit ball. -/
theorem ballAugment_det_le (hk : 0 < k) (z : Fin (k+1) → EuclideanSpace ℝ (Fin k))
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    |(ballAugment z).det| ≤ √((k : ℝ) + 1) * (((k : ℝ) + 1) / k) ^ ((k : ℝ) / 2) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := gram_det_bound (scaledAugment z (√(k : ℝ))⁻¹) (b := ((k : ℝ) + 1) / k)
    (by
      intro i
      rw [Fin.sum_univ_succ]
      simp only [scaledAugment, of_apply, Fin.cons_zero, Fin.cons_succ, inv_pow, sq_sqrt hk'.le]
      have hi := pow_le_pow_left₀ (norm_nonneg _) (hz i) 2
      rw [EuclideanSpace.norm_sq_eq] at hi
      simp only [Real.norm_eq_abs, sq_abs, one_pow] at hi
      rw [add_div, div_self hk'.ne', one_div, add_comm]
      exact add_le_add_left hi _)
  rw [scaledAugment_det, mul_pow, inv_pow, sq_sqrt hk'.le, inv_mul_le_iff₀ hk',
    pow_succ _ k, ← mul_assoc, mul_comm (k : ℝ), mul_assoc, mul_div_cancel₀ _ hk'.ne'] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, sq_sqrt (by positivity), ← rpow_mul_natCast (by positivity :
    0 ≤ ((k : ℝ) + 1) / k), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    rpow_natCast, mul_comm]
  exact h

end PachSelection
