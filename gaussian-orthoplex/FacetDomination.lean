module

public import Mathlib

@[expose] public section
open MeasureTheory ProbabilityTheory Set

namespace GaussianOrthoplex
noncomputable section

def shiftExponent (t r s : ℝ) := -s ^ 2 / 2 - r * (s ^ 2 + t * s) - r ^ 2 * (s + t) ^ 2 / 2

def shiftIntegrand (t : ℝ) (g : ℝ → ℝ) (r s : ℝ) :=
  (1 + r) * gaussianPDFReal 0 1 0 * Real.exp (shiftExponent t r s) * g s

def shiftDerivative (t : ℝ) (g : ℝ → ℝ) (r s : ℝ) :=
  (1 - (1 + r) * (s ^ 2 + t * s + r * (s + t) ^ 2)) * gaussianPDFReal 0 1 0 *
    Real.exp (shiftExponent t r s) * g s

def shiftMajorant (t s : ℝ) :=
  gaussianPDFReal 0 1 0 * Real.exp (t ^ 2) *
    ((1 + 8 * t ^ 2) * Real.exp (-(1 / 4) * s ^ 2) + 8 * (s ^ 2 * Real.exp (-(1 / 4) * s ^ 2)))

theorem shiftMajorant_integrable (t : ℝ) : Integrable (shiftMajorant t) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have h₂ := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (-1 : ℝ) < 2)
  simp only [Real.rpow_two] at h₂
  exact ((h₀.const_mul (1 + 8 * t ^ 2)).add (h₂.const_mul 8)).const_mul _

private theorem shift_exp_bound (t r s : ℝ) (hr : |r| ≤ 1 / 8) :
    Real.exp (shiftExponent t r s) ≤ Real.exp (t ^ 2) * Real.exp (-(1 / 4) * s ^ 2) := by
  have hK : |s ^ 2 + t * s| ≤ 2 * (s ^ 2 + t ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg (s - t)]
  have h := mul_le_mul hr hK (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h
  rw [← Real.exp_add, Real.exp_le_exp, shiftExponent]
  linarith only [(abs_le.mp h).1, sq_nonneg t, mul_nonneg (sq_nonneg r) (sq_nonneg (s + t))]

private theorem shift_poly_bound (t r s : ℝ) (hr : |r| ≤ 1 / 8) :
    |1 - (1 + r) * (s ^ 2 + t * s + r * (s + t) ^ 2)| ≤ 1 + 8 * (s ^ 2 + t ^ 2) := by
  have hK : |s ^ 2 + t * s| ≤ 2 * (s ^ 2 + t ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg (s - t)]
  have h₁ : |1 + r| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    linarith only [hr]
  have h₂ : |r * (s + t) ^ 2| ≤ 2 * (s ^ 2 + t ^ 2) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (s + t))]
    refine (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hr] : |r| ≤ 1)).trans ?_
    nlinarith [sq_nonneg (s - t)]
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_mul]
  have h₃ := (abs_add_le _ _).trans (add_le_add hK h₂)
  linarith only [mul_le_mul h₁ h₃ (abs_nonneg _) (by norm_num)]

theorem shiftDerivative_bound (t : ℝ) {g : ℝ → ℝ} (hg : ∀ s, |g s| ≤ 1)
    (r s : ℝ) (hr : |r| ≤ 1 / 8) : ‖shiftDerivative t g r s‖ ≤ shiftMajorant t s := by
  have hp := gaussianPDFReal_nonneg 0 1 0
  rw [Real.norm_eq_abs, shiftDerivative, abs_mul, abs_mul, abs_mul, abs_of_nonneg hp,
    abs_of_pos (Real.exp_pos _)]
  refine (mul_le_of_le_one_right (by positivity) (hg s)).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (shift_poly_bound t r s hr) hp)
    (shift_exp_bound t r s hr) (Real.exp_pos _).le (by positivity)).trans ?_
  unfold shiftMajorant
  exact le_of_eq (by ring)

end
end GaussianOrthoplex
