module

public import PachCofactor

/-! # Failure of the mixed-minor comparison in dimension three

The first color is numbered zero. The full draw used in `frameCofactor`
includes this color, whose mass sums to one. Its value does not enter the
Gram determinant of the last two rows.
-/

@[expose] public section

namespace PachSelection

open Matrix Finset

/-- The original diagonal entries, indexed by color and then coordinate. -/
noncomputable def minorOriginal : Fin 3 → Fin 3 → ℝ :=
  ![![7/20, 7/20, 6/20], ![13/20, 0, 7/20], ![0, 13/20, 7/20]]

/-- Diagonals after mixing with the isotropic law with probability `3/23`. -/
noncomputable def minorMixed : Fin 3 → Fin 3 → ℝ :=
  ![![8/23, 8/23, 7/23], ![14/23, 1/23, 8/23], ![1/23, 14/23, 8/23]]

theorem minor_mixture (i : Fin 3) :
    diagonal (minorMixed i) = (1 - 3/23 : ℝ) • diagonal (minorOriginal i) +
      (3/23 : ℝ) • ((1/3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  ext a b
  by_cases hab : a = b
  · subst b
    fin_cases i <;> fin_cases a <;> norm_num [minorMixed, minorOriginal]
  · simp [hab]

theorem minor_mixed_positive (i k : Fin 3) : 0 < minorMixed i k := by
  fin_cases i <;> fin_cases k <;> norm_num [minorMixed]

theorem minor_original_sums :
    (∀ i, ∑ k, minorOriginal i k = 1) ∧ (∀ k, ∑ i, minorOriginal i k = 1) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [minorOriginal, Fin.sum_univ_succ]

theorem minor_mixed_sums :
    (∀ i, ∑ k, minorMixed i k = 1) ∧ (∀ k, ∑ i, minorMixed i k = 1) := by
  constructor <;> intro i <;> fin_cases i <;> norm_num [minorMixed, Fin.sum_univ_succ]

section Moments

variable {κ : Fin 3 → Type*} (X : ∀ i, κ i → Fin 3 → ℝ)

/-- `Δ` of the paper: volume of the two rows left after deleting color zero. -/
noncomputable def minorDelta (J : ∀ i, κ i) : ℝ :=
  let B := Matrix.of ![X 1 (J 1), X 2 (J 2)]
  Real.sqrt (B * Bᵀ).det

/-- Cyclic order keeps the sign of each of the three cofactors. -/
theorem minor_cofactor_eq (J : ∀ i, κ i) (k : Fin 3) :
    frameCofactor X 0 J k =
      X 1 (J 1) (![1, 2, 0] k) * X 2 (J 2) (![2, 0, 1] k) -
      X 1 (J 1) (![2, 0, 1] k) * X 2 (J 2) (![1, 2, 0] k) := by
  have he := dotProduct_frameCofactor X 0 J (Pi.single k 1)
  rw [single_dotProduct, one_mul] at he
  rw [he, det_fin_three]
  fin_cases k <;> norm_num [Pi.single_apply]
  ring

theorem minorDelta_sq (J : ∀ i, κ i) :
    minorDelta X J ^ 2 = ∑ k, frameCofactor X 0 J k ^ 2 := by
  let B := Matrix.of ![X 1 (J 1), X 2 (J 2)]
  have h : (B * Bᵀ).det = ∑ k, frameCofactor X 0 J k ^ 2 := by
    simp only [det_fin_two, Matrix.mul_apply, transpose_apply]
    simp [B, Fin.sum_univ_succ, minor_cofactor_eq]
    ring
  change Real.sqrt (B * Bᵀ).det ^ 2 = _
  rw [h, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

variable [∀ i, Fintype (κ i)] (p : ∀ i, κ i → ℝ)

/-- Diagonal of the cofactor second moment under the actual product law. -/
noncomputable def minorCofactorMoment (p : ∀ i, κ i → ℝ) (X : ∀ i, κ i → Fin 3 → ℝ)
    (k : Fin 3) : ℝ :=
  ∑ J : ∀ i, κ i, (∏ i, p i (J i)) * frameCofactor X 0 J k ^ 2

/-- Expected square of the volume, not the square of its expectation. -/
noncomputable def minorDeltaMoment (p : ∀ i, κ i → ℝ) (X : ∀ i, κ i → Fin 3 → ℝ) : ℝ :=
  ∑ J : ∀ i, κ i, (∏ i, p i (J i)) * minorDelta X J ^ 2

theorem minorDeltaMoment_eq : minorDeltaMoment p X = ∑ k, minorCofactorMoment p X k := by
  simp only [minorDeltaMoment, minorDelta_sq, Finset.mul_sum, minorCofactorMoment]
  rw [sum_comm]

variable {X p} {A : Fin 3 → Fin 3 → ℝ}

/-- Independence factors each term of the squared two-row minor. -/
private theorem minor_product (hs : ∑ j, p 0 j = 1) (a b c d : Fin 3) :
    (∑ J : ∀ i, κ i, (∏ i, p i (J i)) *
      (X 1 (J 1) a * X 1 (J 1) b * (X 2 (J 2) c * X 2 (J 2) d))) =
    frameMoment (p 1) (X 1) a b * frameMoment (p 2) (X 2) c d := by
  classical
  let u : Fin 3 → Fin 3 := ![0, a, c]
  let v : Fin 3 → Fin 3 := ![0, b, d]
  let g (i : Fin 3) (j : κ i) := p i j * (if i = 0 then 1 else X i j (u i) * X i j (v i))
  calc
    _ = ∑ J : ∀ i, κ i, ∏ i, g i (J i) := by
      refine sum_congr rfl fun J _ => ?_
      norm_num [g, u, v, Fin.prod_univ_succ]
      ring!
    _ = ∏ i, ∑ j, g i j := by rw [prod_univ_sum, Fintype.piFinset_univ]
    _ = _ := by
      norm_num [g, u, v, Fin.prod_univ_succ, hs, frameMoment, Matrix.sum_apply, vecMulVec_apply]
      rfl

theorem minorCofactorMoment_diagonal (hs : ∑ j, p 0 j = 1)
    (hA : ∀ i, frameMoment (p i) (X i) = diagonal (A i)) (k : Fin 3) :
    minorCofactorMoment p X k =
      A 1 (![1, 2, 0] k) * A 2 (![2, 0, 1] k) + A 1 (![2, 0, 1] k) * A 2 (![1, 2, 0] k) := by
  let a : Fin 3 := ![1, 2, 0] k
  let b : Fin 3 := ![2, 0, 1] k
  have hab : a ≠ b := by fin_cases k <;> decide
  calc
    _ = frameMoment (p 1) (X 1) a a * frameMoment (p 2) (X 2) b b +
        frameMoment (p 1) (X 1) b b * frameMoment (p 2) (X 2) a a -
        2 * (frameMoment (p 1) (X 1) a b * frameMoment (p 2) (X 2) b a) := by
      rw [← minor_product hs a a b b, ← minor_product hs b b a a, ← minor_product hs a b b a,
        Finset.mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun J _ => ?_
      rw [minor_cofactor_eq]
      dsimp only [a, b]
      ring
    _ = A 1 a * A 2 b + A 1 b * A 2 a := by simp [hA, diagonal_apply, hab]

/-- Integrating the first row against its diagonal moment contracts the
cofactor variances with that diagonal. No basis hypothesis is needed. -/
theorem minor_frameWeight (hs : ∑ j, p 0 j = 1)
    (hA : frameMoment (p 0) (X 0) = diagonal (A 0)) :
    (∑ J, frameWeight p X J) = ∑ k, A 0 k * minorCofactorMoment p X k := by
  classical
  have hm (v : Fin 3 → ℝ) : (∑ j, p 0 j * (X 0 j ⬝ᵥ v) ^ 2) = ∑ k, A 0 k * v k ^ 2 := by
    calc
      _ = frameMass (vecMulVec v v) (p 0) (X 0) := by
        refine sum_congr rfl fun j _ => ?_
        simp only [frameFactor, mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_succ,
          Finset.univ_eq_empty, sum_empty]
        ring
      _ = _ := by
        rw [frameMass_eq_trace, hA]
        refine sum_congr rfl fun k _ => ?_
        change (diagonal (A 0) * vecMulVec v v) k k = _
        rw [diagonal_mul, vecMulVec_apply, sq]
  let f := fun J : ∀ i, κ i => (Matrix.of fun i => X i (J i)).det ^ 2
  have hf (J : ∀ i, κ i) (j : κ 0) :
      f (Function.update J 0 j) = (X 0 j ⬝ᵥ frameCofactor X 0 J) ^ 2 := by
    rw [dotProduct_frameCofactor_index]
  change (∑ J : ∀ i, κ i, (∏ i, p i (J i)) * f J) = _
  rw [← sum_frameProduct_resample 0 hs f]
  simp_rw [hf, hm, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [minorCofactorMoment, Finset.mul_sum]
  exact sum_congr rfl fun J _ => mul_left_comm _ _ _

/-- Exact original values for every realization of the three moments. -/
theorem minor_original_moments (hs : ∑ j, p 0 j = 1)
    (hA : ∀ i, frameMoment (p i) (X i) = diagonal (minorOriginal i)) :
    minorCofactorMoment p X = ![91/400, 91/400, 169/400] ∧
    minorDeltaMoment p X = 351/400 ∧ (∑ J, frameWeight p X J) = 2288/8000 ∧
    minorDeltaMoment p X - 3 * (∑ J, frameWeight p X J) = 156/20^3 ∧
    3 * (∑ J, frameWeight p X J) < minorDeltaMoment p X := by
  have hc : minorCofactorMoment p X = ![91/400, 91/400, 169/400] := by
    funext k
    rw [minorCofactorMoment_diagonal hs hA]
    fin_cases k <;> norm_num [minorOriginal]
  refine ⟨hc, ?_⟩
  rw [minorDeltaMoment_eq, minor_frameWeight (A := minorOriginal) hs (hA 0), hc]
  norm_num [minorOriginal, Fin.sum_univ_succ]

/-- Explicit positive perturbation: the mixed-minor inequality still fails. -/
theorem minor_mixed_moments (hs : ∑ j, p 0 j = 1)
    (hA : ∀ i, frameMoment (p i) (X i) = diagonal (minorMixed i)) :
    minorCofactorMoment p X = ![120/23^2, 120/23^2, 197/23^2] ∧
    minorDeltaMoment p X = 437/23^2 ∧ (∑ J, frameWeight p X J) = 3299/23^3 ∧
    minorDeltaMoment p X - 3 * (∑ J, frameWeight p X J) = 154/23^3 ∧
    3 * (∑ J, frameWeight p X J) < minorDeltaMoment p X := by
  have hc : minorCofactorMoment p X = ![120/23^2, 120/23^2, 197/23^2] := by
    funext k
    rw [minorCofactorMoment_diagonal hs hA]
    fin_cases k <;> norm_num [minorMixed]
  refine ⟨hc, ?_⟩
  rw [minorDeltaMoment_eq, minor_frameWeight (A := minorMixed) hs (hA 0), hc]
  norm_num [minorMixed, Fin.sum_univ_succ]

end Moments

#check minor_mixture
#print axioms minor_mixture
#check minor_mixed_positive
#print axioms minor_mixed_positive
#check minor_original_sums
#print axioms minor_original_sums
#check minor_mixed_sums
#print axioms minor_mixed_sums
#check minorDelta_sq
#print axioms minorDelta_sq
#check minorCofactorMoment_diagonal
#print axioms minorCofactorMoment_diagonal
#check minor_frameWeight
#print axioms minor_frameWeight
#check minor_original_moments
#print axioms minor_original_moments
#check minor_mixed_moments
#print axioms minor_mixed_moments

end PachSelection

end
