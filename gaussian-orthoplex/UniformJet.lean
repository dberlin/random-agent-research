module

public import Mathlib

@[expose] public section
open Real Set
namespace GaussianOrthoplex.Uniform

/-- Nonnegativity of an exponential polynomial with a degree-five remainder. -/
def Jet (k a b c d e p q r s t u : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → 0 ≤ (a * x ^ 2 + b * x + c) * exp x + (d * x + e) * exp (k * x) +
    p + q * x + r * x ^ 2 + s * x ^ 3 + t * x ^ 4 + u * x ^ 5

private theorem jet_deriv (k a b c d e p q r s t u x : ℝ) :
    HasDerivAt (fun y => (a * y ^ 2 + b * y + c) * exp y + (d * y + e) * exp (k * y) +
      p + q * y + r * y ^ 2 + s * y ^ 3 + t * y ^ 4 + u * y ^ 5)
      ((a * x ^ 2 + (b + 2 * a) * x + (c + b)) * exp x +
      (k * d * x + (d + k * e)) * exp (k * x) + q + 2 * r * x +
      3 * s * x ^ 2 + 4 * t * x ^ 3 + 5 * u * x ^ 4 + 0 * x ^ 5) x := by
  have h := hasDerivAt_id' x
  have h₁ := (((((h.fun_pow 2).const_mul a).fun_add (h.const_mul b)).add_const c).fun_mul
    (hasDerivAt_exp x))
  have h₂ := ((h.const_mul d).add_const e).fun_mul (h.const_mul k).exp
  have h₃ := (((h₁.fun_add h₂).add_const p).fun_add (h.const_mul q)).fun_add
    ((h.fun_pow 2).const_mul r)
  have h₄ := (h₃.fun_add ((h.fun_pow 3).const_mul s)).fun_add ((h.fun_pow 4).const_mul t)
  exact (h₄.fun_add ((h.fun_pow 5).const_mul u)).congr_deriv (by ring)

theorem jet_step {k a b c d e p q r s t u : ℝ} (hz : c + e + p = 0)
    (hd : Jet k a (b + 2 * a) (c + b) (k * d) (d + k * e) q (2 * r) (3 * s) (4 * t) (5 * u) 0) :
    Jet k a b c d e p q r s t u := by
  have hd' := jet_deriv k a b c d e p q r s t u
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun x _ => (hd' x).continuousAt.continuousWithinAt)
    (fun x _ => (hd' x).hasDerivWithinAt) (fun x hx => hd x (interior_subset hx))
  intro x hx
  have h := hm self_mem_Ici (mem_Ici.mpr hx) hx
  simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), zero_pow (by decide : (5 : ℕ) ≠ 0), zero_add, add_zero,
    exp_zero, mul_one, hz] using h

/-- Only the fifth derivative must be estimated on the whole half-line. -/
theorem jet_fifth {k a b c d p q r s t u : ℝ}
    (h₀ : c + p = 0) (h₁ : c + b + d + q = 0) (h₂ : c + 2 * b + 2 * a + 2 * k * d + 2 * r = 0)
    (h₃ : c + 3 * b + 6 * a + 3 * k ^ 2 * d + 6 * s = 0)
    (h₄ : c + 4 * b + 12 * a + 4 * k ^ 3 * d + 24 * t = 0)
    (h₅ : ∀ x : ℝ, 0 ≤ x → 0 ≤ (a * x ^ 2 + (b + 10 * a) * x + (c + 5 * b + 20 * a)) * exp x +
      (k ^ 5 * d * x + 5 * k ^ 4 * d) * exp (k * x) + 120 * u) :
    Jet k a b c d 0 p q r s t u := by
  refine jet_step (by linarith only [h₀]) (jet_step (by linarith only [h₁])
    (jet_step (by linarith only [h₂]) (jet_step (by linarith only [h₃])
      (jet_step (by linarith only [h₄]) ?_))))
  intro x hx
  exact (h₅ x hx).trans_eq (by ring)

end GaussianOrthoplex.Uniform
