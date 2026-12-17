module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! The scalar part of the concentrated-answer argument. `A` is the expected
product over missing labels; `H₀` and `H₁` are the two forced scores. -/
namespace Overlap
open Real Set

theorem concentration_gap {A A' H₀ H₁ : ℝ → ℝ} {K p : ℝ} (hk : 2 ≤ K)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (initial : 3/4 ≤ A 0) (final : A 1 ≤ exp (-8*K))
    (diff : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt A (A' u) u)
    (absent : ∀ u ∈ Icc (0:ℝ) 1, -A' u ≤ p * H₀ u)
    (singleton : ∀ u ∈ Icc (0:ℝ) 1, p * H₁ u ≤ 3*K * A u) :
    ∃ u ∈ Icc (0:ℝ) 1, exp (-6*K) < H₀ u - H₁ u := by
  by_contra! small
  let δ := exp (-6*K)
  have hd : 0 < δ := exp_pos _
  let F (u : ℝ) := exp (3*K*u) * (A u + δ)
  let B (u : ℝ) := exp (3*K*u) * (3*K*1) * (A u + δ) + exp (3*K*u) * A' u
  have derivF (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : HasDerivAt F (B u) u := by
    exact ((hasDerivAt_id' u).const_mul (3*K)).exp.mul ((diff u hu).add_const δ)
  have inc : MonotoneOn F (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun u hu => (derivF u hu).continuousAt.continuousWithinAt)
      (fun u hu => (derivF u (interior_subset hu)).hasDerivWithinAt)
    intro u hu
    have mem := interior_subset hu
    have gap : H₀ u - H₁ u ≤ δ := small u mem
    have a : 0 ≤ 3*K*(A u + δ) + A' u := by
      linarith [absent u mem, singleton u mem, mul_le_mul_of_nonneg_left gap hp,
        mul_le_mul_of_nonneg_right hp' hd.le, mul_le_mul_of_nonneg_right hk hd.le]
    unfold B
    linarith [mul_nonneg (exp_pos (3*K*u)).le a]
  have e := inc (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) zero_le_one
  simp only [F, mul_zero, exp_zero, one_mul, mul_one] at e
  have bound (x : ℝ) (hx : x ≤ -6) : exp x ≤ 1/7 := by
    have h : 7 ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
    have a := mul_le_mul_of_nonneg_left h (exp_pos x).le
    rw [← exp_add, add_neg_cancel, exp_zero] at a
    linarith
  have top := mul_le_mul_of_nonneg_left final (exp_pos (3*K)).le
  rw [← exp_add] at top
  have right : exp (3*K) * δ ≤ 1/7 := by
    unfold δ
    rw [← exp_add]
    apply bound
    linarith
  linarith [bound (3*K + -8*K) (by linarith)]

#print axioms concentration_gap
end Overlap
