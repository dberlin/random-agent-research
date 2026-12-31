module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open MeasureTheory ProbabilityTheory

abbrev standard := gaussianReal 0 1

/-- The conditional success probability of one halfspace given a common
Gaussian coordinate. -/
structure SymmetricFactor where
  T : ℝ → ℝ
  meas : Measurable T
  pos : ∀ x, 0 < T x
  lt : ∀ x, T x < 1
  symm : ∀ x, T (-x) = 1-T x

lemma integral_positive {f : ℝ → ℝ} (hi : Integrable f standard) (hp : ∀ x, 0 < f x) :
    0 < ∫ x, f x ∂standard := by
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi,
    show Function.support f = Set.univ from Set.eq_univ_of_forall (fun x => (hp x).ne'),
    measure_univ]
  exact zero_lt_one

namespace SymmetricFactor
variable (F : SymmetricFactor)

def moment (n : ℕ) := ∫ x, F.T x ^ n ∂standard

lemma integrable (n : ℕ) : Integrable (fun x => F.T x ^ n) standard := by
  refine (integrable_const (μ := standard) (1:ℝ)).mono' (F.meas.pow_const n).aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (pow_pos (F.pos x) n)]
    exact pow_le_one₀ (F.pos _).le (F.lt _).le

lemma moment_pos (n : ℕ) : 0 < F.moment n :=
  integral_positive (F.integrable n) (fun x => pow_pos (F.pos x) _)

lemma adjacent (n : ℕ) : F.moment (n+1)^2 ≤ F.moment n*F.moment (n+2) := by
  let a := F.moment n
  let b := F.moment (n+1)
  have h : 0 ≤ ∫ x, (a^2 * F.T x^(n+2) - 2*a*b * F.T x^(n+1) + b^2 * F.T x^n) ∂standard := by
    apply integral_nonneg
    intro x
    change 0 ≤ a^2 * F.T x^(n+2) - 2*a*b * F.T x^(n+1) + b^2 * F.T x^n
    refine (mul_nonneg (pow_pos (F.pos x) n).le (sq_nonneg (a*F.T x-b))).trans_eq ?_
    rw [pow_succ (F.T x) (n+1),pow_succ (F.T x) n]
    ring
  have h₁ := (F.integrable (n+2)).const_mul (a^2)
  have h₂ := (F.integrable (n+1)).const_mul (2*a*b)
  have h₃ := (F.integrable n).const_mul (b^2)
  have h₁₂ : Integrable (fun x => a^2 * F.T x^(n+2) - 2*a*b * F.T x^(n+1)) standard :=
    h₁.sub h₂
  rw [integral_add h₁₂ h₃,integral_sub h₁ h₂,integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  change 0 ≤ a^2 * F.moment (n+2) - 2*a*b * b + b^2 * a at h
  apply le_of_mul_le_mul_left _ (F.moment_pos n)
  change a*b^2 ≤ a*(a*F.moment (n+2))
  linarith only [h]

lemma slope (i n : ℕ) (hi : i ≤ n) : F.moment (i+1)*F.moment n ≤ F.moment i*F.moment (n+1) := by
  induction n,hi using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ n _ ih =>
    apply le_of_mul_le_mul_right _ (F.moment_pos n)
    linarith only [mul_le_mul_of_nonneg_right ih (F.moment_pos (n+1)).le,
      mul_le_mul_of_nonneg_left (F.adjacent n) (F.moment_pos i).le]

lemma extrapolate (i m : ℕ) :
    F.moment (i+m)^(m+1) ≤ F.moment i * F.moment (i+m+1)^m := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    have h := ih (i+1)
    rw [show i+1+m = i+m.succ by omega] at h
    have hs := F.slope i (i+m.succ) (by omega)
    rw [pow_succ _ m.succ,pow_succ (F.moment (i+m.succ+1)) m]
    refine (mul_le_mul_of_nonneg_right h (F.moment_pos _).le).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hs (pow_nonneg (F.moment_pos (i+m.succ+1)).le m)]

/-- Log-convexity is needed only at integer exponents. Taking `2` and
`n-2` rather than twice `n/2` avoids a separate odd-dimensional case. -/
theorem product_interpolation (m : ℕ) :
    F.moment (m+3)^(m+4) ≤ F.moment (m+4)^(m+2) * (F.moment 2 * F.moment (m+2)) := by
  have h₁ := F.extrapolate 2 (m+1)
  rw [show 2+(m+1) = m+3 by omega] at h₁
  have h₂ := F.adjacent (m+2)
  have h := mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg (F.moment_pos _).le
    (pow_nonneg (F.moment_pos _).le _))
  rw [← pow_add] at h
  rw [pow_succ _ (m+1)]
  refine h.trans_eq ?_
  ring

end SymmetricFactor
end PachSelection.Spherical
