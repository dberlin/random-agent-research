module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset MeasureTheory Real
open scoped Matrix

variable {ι : Type} [DecidableEq ι]

abbrev ArrayOn (ι : Type) := ι → ι → ℝ

/-- A covariance on the selected coordinates. No definiteness is required
outside `I`; in particular the whole Gram matrix of facet normals is singular. -/
def Positive (I : Finset ι) (A : ArrayOn ι) : Prop :=
  (∀ i ∈ I, ∀ j ∈ I, A i j = A j i) ∧
  ∀ v : ι → ℝ, (∃ i ∈ I, v i ≠ 0) → 0 < ∑ i ∈ I, ∑ j ∈ I, v i * A i j * v j

def block (I : Finset ι) (A : ArrayOn ι) : Matrix (↥I) (↥I) ℝ :=
  Matrix.of fun i j => A i.val j.val

/-- The constant density factor cancels between the two integrals. -/
def kernel (I : Finset ι) (A : ArrayOn ι) (x : ↥I → ℝ) : ℝ :=
  exp (-(x ⬝ᵥ ((block I A)⁻¹ *ᵥ x)) / 2)

/-- The actual Gaussian orthant probability (the positive and negative
orthants have the same probability by central symmetry). -/
def probability (I : Finset ι) (A : ArrayOn ι) : ℝ :=
  (∫ x : ↥I → ℝ, (∏ i, if 0 < x i then (1 : ℝ) else 0) * kernel I A x) /
    (∫ x : ↥I → ℝ, kernel I A x)

/-- Normalize by the probability at independence. -/
def ratio (I : Finset ι) (A : ArrayOn ι) := (2 : ℝ)^I.card * probability I A

lemma ratio_nonneg (I : Finset ι) (A : ArrayOn ι) : 0 ≤ ratio I A := by
  unfold ratio probability
  refine mul_nonneg (by positivity) (div_nonneg (integral_nonneg fun x => ?_)
    (integral_nonneg fun x => (exp_pos _).le))
  exact mul_nonneg (prod_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl) (exp_pos _).le

def diag (A : ArrayOn ι) : ArrayOn ι := fun i j => if i = j then A i i else 0

lemma kernel_diag (I : Finset ι) (A : ArrayOn ι) (ha : ∀ i ∈ I, 0 < A i i) (x : ↥I → ℝ) :
    kernel I (diag A) x = ∏ i, exp (-(1 / (2 * A i.val i.val)) * x i ^ 2) := by
  have he : block I (diag A) = Matrix.diagonal (fun i : ↥I => A i.val i.val) := by
    ext i j
    simp [block, diag, Matrix.diagonal_apply]
  have hinv : (block I (diag A))⁻¹ = Matrix.diagonal (fun i : ↥I => (A i.val i.val)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [he, Matrix.diagonal_mul_diagonal]
    have h (i : ↥I) : A i.val i.val * (A i.val i.val)⁻¹ = 1 := mul_inv_cancel₀ (ha _ i.property).ne'
    simp only [h, Matrix.diagonal_one]
  rw [kernel, hinv, ← Real.exp_sum]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, ← sum_neg_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  ring

lemma ratio_diag (I : Finset ι) (A : ArrayOn ι) (ha : ∀ i ∈ I, 0 < A i i) :
    ratio I (diag A) = 1 := by
  let b (i : ↥I) := 1 / (2 * A i.val i.val)
  have hp (i : ↥I) : 0 < b i := div_pos zero_lt_one (mul_pos (by norm_num) (ha _ i.property))
  have he (i : ↥I) : (∫ z : ℝ, (if 0 < z then (1 : ℝ) else 0) * exp (-b i * z ^ 2)) =
      √(π / b i) / 2 := by
    rw [← integral_gaussian_Ioi (b i), ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with z
    simp [Set.indicator]
  have hpos : 0 < ∏ i, √(π / b i) :=
    prod_pos fun i _ => Real.sqrt_pos.mpr (div_pos pi_pos (hp i))
  unfold ratio probability
  simp_rw [kernel_diag I A ha, ← prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : ↥I) (z : ℝ) =>
      (if 0 < z then (1 : ℝ) else 0) * exp (-b i * z ^ 2)),
    integral_fintype_prod_volume_eq_prod (fun (i : ↥I) (z : ℝ) => exp (-b i * z ^ 2))]
  simp only [he, integral_gaussian, prod_div_distrib, prod_const, card_univ, Fintype.card_coe]
  field_simp

end PachSelection.Orthant
