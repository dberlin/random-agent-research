module

public import PachRecovery
public import PachPositive
public import PachRankOne
public import PachAffineSlice

@[expose] public section

namespace PachSelection

open Finset MvPolynomial Matrix

variable {d : ℕ}

theorem pairedDet_leftAffine (y : Fin d → Fin d → ℝ)
    (G : Fin d → Matrix (Fin d) (Fin d) ℝ) : LeftAffine (pairedDet y G) := by
  intro i x z t
  let A := ∑ j, (Function.update x i 0 j • vecMulVec (y j) (y j) + z j • G j)
  have he (r : ℝ) : groupedEval (pairedDet y G) (Function.update x i r) z =
      (A + r • vecMulVec (y i) (y i)).det := by
    rw [pairedDet_eval]
    congr 1
    unfold A
    rw [← sum_ite_eq' univ i (fun j => r • vecMulVec (y j) (y j)) |>.trans
      (ite_eq_left (mem_univ i)), ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst j
      simp [add_comm]
    · simp [h]
  rw [he, he, he, zero_smul, add_zero, one_smul, det_rankOne_affine]

variable {ι : Fin d → Type*} [∀ i, Fintype (ι i)]

theorem pairedDet_nonneg (y : Fin d → Fin d → ℝ)
    (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (m : (Fin d ⊕ Fin d) →₀ ℕ) :
    0 ≤ (pairedDet y (rowMoment w v)).coeff m := by
  let label : (Σ i, Option (ι i)) → Fin d ⊕ Fin d := fun ⟨i, a⟩ =>
    Option.elim a (Sum.inl i) (fun _ => Sum.inr i)
  let mass : (Σ i, Option (ι i)) → ℝ := fun ⟨i, a⟩ => Option.elim a 1 (w i)
  let row : (Σ i, Option (ι i)) → Fin d → ℝ := fun ⟨i, a⟩ => Option.elim a (y i) (v i)
  have hm : ∀ a, 0 ≤ mass a := by
    rintro ⟨i, _ | a⟩
    · exact zero_le_one
    · exact hw i a
  simpa [pairedDet, Fintype.sum_sigma, Fintype.sum_option, label, mass, row,
    rowMoment, Matrix.sum_apply, vecMulVec_apply, mul_sum] using
    rankOnePencil_coeff_nonneg label mass row hm m

end PachSelection
