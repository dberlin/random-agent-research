module

public import Mathlib

@[expose] public section
namespace GaussianOrthoplex
open Real Set

private theorem rising_from_zero {f g : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hg x (interior_subset hx))
  intro x hx
  exact h0.symm.trans_le (hm self_mem_Ici (mem_Ici.mpr hx) hx)

private theorem tilt_fourth (x : ℝ) :
    HasDerivAt (fun z => (z ^ 2 + 2) * sinh z - 2 * z * cosh z) (x ^ 2 * cosh x) x := by
  have d := hasDerivAt_id' x
  exact ((((d.fun_pow 2).add_const 2).fun_mul (hasDerivAt_sinh x)).fun_sub
    ((d.const_mul 2).fun_mul (hasDerivAt_cosh x))).congr_deriv (by ring)

private theorem tilt_third (x : ℝ) :
    HasDerivAt (fun z => (z ^ 2 + 6) * cosh z - 4 * z * sinh z - 6)
      ((x ^ 2 + 2) * sinh x - 2 * x * cosh x) x := by
  have d := hasDerivAt_id' x
  exact (((((d.fun_pow 2).add_const 6).fun_mul (hasDerivAt_cosh x)).fun_sub
    ((d.const_mul 4).fun_mul (hasDerivAt_sinh x))).sub_const 6).congr_deriv (by ring)

private theorem tilt_second (x : ℝ) :
    HasDerivAt (fun z => (z ^ 2 + 12) * sinh z - 6 * z * cosh z - 6 * z)
      ((x ^ 2 + 6) * cosh x - 4 * x * sinh x - 6) x := by
  have d := hasDerivAt_id' x
  exact (((((d.fun_pow 2).add_const 12).fun_mul (hasDerivAt_sinh x)).fun_sub
    ((d.const_mul 6).fun_mul (hasDerivAt_cosh x))).fun_sub (d.const_mul 6)).congr_deriv (by ring)

private theorem tilt_first (x : ℝ) :
    HasDerivAt (fun z => (z ^ 2 + 20) * cosh z - 8 * z * sinh z - 3 * z ^ 2 - 20)
      ((x ^ 2 + 12) * sinh x - 6 * x * cosh x - 6 * x) x := by
  have d := hasDerivAt_id' x
  exact ((((((d.fun_pow 2).add_const 20).fun_mul (hasDerivAt_cosh x)).fun_sub
    ((d.const_mul 8).fun_mul (hasDerivAt_sinh x))).fun_sub
      ((d.fun_pow 2).const_mul 3)).sub_const 20).congr_deriv (by ring)

private theorem tilt_doubled_nonneg (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (x ^ 2 + 20) * cosh x - 8 * x * sinh x - 3 * x ^ 2 - 20 := by
  have h3 := rising_from_zero (by norm_num) tilt_fourth
    (fun z _ => mul_nonneg (sq_nonneg z) (cosh_pos z).le)
  have h2 := rising_from_zero (by norm_num) tilt_third h3
  have h1 := rising_from_zero (by norm_num) tilt_second h2
  exact rising_from_zero (by norm_num) tilt_first h1 x hx

/-- Denominator-free tilted-uniform moment inequality in the dimensionless tilt. -/
theorem tilt_hyperbolic_nonneg (w : ℝ) :
    0 ≤ (w ^ 2 + 5) * sinh w ^ 2 - w ^ 2 - 4 * w * sinh w * cosh w := by
  have aux (z : ℝ) (hz : 0 ≤ z) :
      0 ≤ (z ^ 2 + 5) * sinh z ^ 2 - z ^ 2 - 4 * z * sinh z * cosh z := by
    have h := tilt_doubled_nonneg (2 * z) (by positivity)
    rw [cosh_two_mul, sinh_two_mul, cosh_sq] at h
    linarith only [h]
  rcases le_total 0 w with hw | hw
  · exact aux w hw
  · have h := aux (-w) (neg_nonneg.mpr hw)
    rw [sinh_neg, cosh_neg] at h
    linarith only [h]

end GaussianOrthoplex
