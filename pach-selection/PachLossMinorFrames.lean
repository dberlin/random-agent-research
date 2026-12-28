module

public import PachLossMinor
public import PachLossRadial

/-! # Deterministic realizations of the two mixed-minor examples

Use the coordinate axes for the first color. For each of the last two,
take four signings of the coordinatewise square root of its diagonal.
Every complementary two-row minor is nonzero by comparison of the
squares of its two terms. This does not use a random rotation argument.
-/

@[expose] public section

namespace PachSelection

open Matrix Finset

def minorSize : Fin 3 → ℕ := ![3, 4, 4]

noncomputable def minorSigns : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

noncomputable def minorSigned (x : Fin 3 → ℝ) (j : Fin 4) (k : Fin 3) : ℝ :=
  minorSigns j k * √(x k)

private theorem minorSigned_sq {x : Fin 3 → ℝ} (hx : ∀ k, 0 ≤ x k) (j : Fin 4) (k : Fin 3) :
    minorSigned x j k ^ 2 = x k := by
  have h : minorSigns j k ^ 2 = 1 := by fin_cases j <;> fin_cases k <;> norm_num [minorSigns]
  rw [minorSigned, mul_pow, h, one_mul, Real.sq_sqrt (hx k)]

private theorem minorSigned_moment {x : Fin 3 → ℝ} (hx : ∀ k, 0 ≤ x k) :
    frameMoment (fun _ => 1/4) (minorSigned x) = diagonal x := by
  have h (a b : Fin 3) : (∑ j, 1/4 * (minorSigns j a * minorSigns j b)) =
      if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> norm_num [minorSigns, Fin.sum_univ_succ]
  ext a b
  rw [frameMoment, Matrix.sum_apply]
  calc
    _ = (∑ j, 1/4 * (minorSigns j a * minorSigns j b)) * (√(x a) * √(x b)) := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
      unfold minorSigned
      ring
    _ = _ := by
      rw [h, diagonal_apply]
      by_cases hab : a = b
      · subst b
        simp [Real.mul_self_sqrt (hx a)]
      · simp [hab]

/-- Axis probabilities followed by two uniform sign laws. -/
noncomputable def minorLaw (A : Fin 3 → Fin 3 → ℝ) : ∀ i, Fin (minorSize i) → ℝ
  | 0 => A 0
  | 1 => fun _ => 1/4
  | 2 => fun _ => 1/4

/-- Three actual lists (of lengths 3, 4 and 4), not a moment-only model. -/
noncomputable def minorFrame (A : Fin 3 → Fin 3 → ℝ) : ∀ i, Fin (minorSize i) → Fin 3 → ℝ
  | 0 => fun j => Pi.single j 1
  | 1 => minorSigned (A 1)
  | 2 => minorSigned (A 2)

variable {A : Fin 3 → Fin 3 → ℝ}

private theorem minorFrame_moments (ha : ∀ i k, 0 ≤ A i k) (i : Fin 3) :
    frameMoment (minorLaw A i) (minorFrame A i) = diagonal (A i) := by
  fin_cases i
  · change frameMoment (A 0) (fun j => Pi.single j 1) = diagonal (A 0)
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [frameMoment, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply,
        diagonal_apply, Fin.sum_univ_succ]
  · exact minorSigned_moment (ha 1)
  · exact minorSigned_moment (ha 2)

private theorem minorFrame_unit (ha : ∀ i k, 0 ≤ A i k) (hr : ∀ i, ∑ k, A i k = 1)
    (i : Fin 3) (j : Fin (minorSize i)) : minorFrame A i j ⬝ᵥ minorFrame A i j = 1 := by
  have hu (l : Fin 3) (s : Fin 4) : minorSigned (A l) s ⬝ᵥ minorSigned (A l) s = 1 := by
    simp only [dotProduct, ← sq, minorSigned_sq (ha l), hr]
  fin_cases i
  · change (Pi.single j (1 : ℝ)) ⬝ᵥ Pi.single j 1 = 1
    rw [single_dotProduct, Pi.single_eq_same, one_mul]
  · exact hu 1 j
  · exact hu 2 j

private theorem minorFrame_basis (ha : ∀ i k, 0 ≤ A i k)
    (hne : ∀ k : Fin 3, A 1 (![1, 2, 0] k) * A 2 (![2, 0, 1] k) ≠
      A 1 (![2, 0, 1] k) * A 2 (![1, 2, 0] k)) (J : ∀ i, Fin (minorSize i)) :
    (Matrix.of fun i => minorFrame A i (J i)).det ≠ 0 := by
  have h := dotProduct_frameCofactor_index (minorFrame A) 0 J (J 0)
  rw [Function.update_eq_self] at h
  have haxis (j : Fin 3) (v : Fin 3 → ℝ) : minorFrame A 0 j ⬝ᵥ v = v j := by
    change Pi.single j (1 : ℝ) ⬝ᵥ v = v j
    rw [single_dotProduct, one_mul]
  have hd := h.symm.trans ((haxis (J 0) (frameCofactor (minorFrame A) 0 J)).trans
    (minor_cofactor_eq (minorFrame A) J (J 0)))
  rw [hd]
  intro he
  have he' := congrArg (fun t : ℝ => t ^ 2) (sub_eq_zero.mp he)
  have h1 (k : Fin 3) : minorFrame A 1 (J 1) k ^ 2 = A 1 k := minorSigned_sq (ha 1) _ _
  have h2 (k : Fin 3) : minorFrame A 2 (J 2) k ^ 2 = A 2 k := minorSigned_sq (ha 2) _ _
  simp only [mul_pow, h1, h2] at he'
  exact hne (J 0) he'

/-- Both tables give positive laws on unit lists with every transversal a basis.
Their commuting second moments sum to the identity, so they already maximize
the fixed-law radial objective. In each case `E Δ² > 3 Z`. -/
theorem minor_basis_frames (hA : A = minorOriginal ∨ A = minorMixed) :
    (∀ i j, 0 < minorLaw A i j) ∧ (∀ i, ∑ j, minorLaw A i j = 1) ∧
    (∀ i j, minorFrame A i j ⬝ᵥ minorFrame A i j = 1) ∧
    (∀ J : ∀ i, Fin (minorSize i), (Matrix.of fun i => minorFrame A i (J i)).det ≠ 0) ∧
    (∀ i, frameMoment (minorLaw A i) (minorFrame A i) = diagonal (A i)) ∧
    (∀ i j, Commute (frameMoment (minorLaw A i) (minorFrame A i))
      (frameMoment (minorLaw A j) (minorFrame A j))) ∧
    (∑ i, frameMoment (minorLaw A i) (minorFrame A i)) = 1 ∧
    minorFrame A ∈ closure (frameOrbit (minorFrame A)) ∧
    IsMaxOn (radialG (minorLaw A)) (closure (frameOrbit (minorFrame A))) (minorFrame A) ∧
    3 * (∑ J, frameWeight (minorLaw A) (minorFrame A) J) <
      minorDeltaMoment (minorLaw A) (minorFrame A) := by
  have ha (i k) : 0 ≤ A i k := by
    rcases hA with rfl | rfl
    · fin_cases i <;> fin_cases k <;> norm_num [minorOriginal]
    · exact (minor_mixed_positive i k).le
  have ha0 (k) : 0 < A 0 k := by
    rcases hA with rfl | rfl
    · fin_cases k <;> norm_num [minorOriginal]
    · exact minor_mixed_positive 0 k
  have hsums : (∀ i, ∑ k, A i k = 1) ∧ (∀ k, ∑ i, A i k = 1) := by
    rcases hA with rfl | rfl
    · exact minor_original_sums
    · exact minor_mixed_sums
  have hp (i j) : 0 < minorLaw A i j := by
    fin_cases i
    · exact ha0 j
    · exact show (0 : ℝ) < 1/4 by norm_num
    · exact show (0 : ℝ) < 1/4 by norm_num
  have hs (i) : ∑ j, minorLaw A i j = 1 := by
    fin_cases i
    · exact hsums.1 0
    · change (∑ _j : Fin 4, (1 : ℝ)/4) = 1
      norm_num
    · change (∑ _j : Fin 4, (1 : ℝ)/4) = 1
      norm_num
  have hne (k : Fin 3) : A 1 (![1, 2, 0] k) * A 2 (![2, 0, 1] k) ≠
      A 1 (![2, 0, 1] k) * A 2 (![1, 2, 0] k) := by
    rcases hA with rfl | rfl
    · fin_cases k <;> norm_num [minorOriginal]
    · fin_cases k <;> norm_num [minorMixed]
  have hu := minorFrame_unit ha hsums.1
  have hm := minorFrame_moments ha
  have hi : (∑ i, frameMoment (minorLaw A i) (minorFrame A i)) = 1 := by
    ext a b
    by_cases hab : a = b
    · subst b
      simp [Matrix.sum_apply, hm, hsums.2]
    · simp [Matrix.sum_apply, hm, hab]
  obtain ⟨hmem, hmax⟩ := radial_identity_optimal hu hp hs hi
  refine ⟨hp, hs, hu, minorFrame_basis ha hne, hm, ?_, hi, hmem, hmax, ?_⟩
  · intro i j
    rw [hm, hm]
    show diagonal (A i) * diagonal (A j) = diagonal (A j) * diagonal (A i)
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp [mul_comm]
  · rcases hA with rfl | rfl
    · exact (minor_original_moments (hs 0) hm).2.2.2.2
    · exact (minor_mixed_moments (hs 0) hm).2.2.2.2

#check minor_basis_frames
#print axioms minor_basis_frames

end PachSelection

end
