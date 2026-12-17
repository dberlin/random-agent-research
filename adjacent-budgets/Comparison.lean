module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Adjacent
open Finset

/-- A successful disclosure requires a miss on the *same* run and supplies
an answer in a public simulation. The right side uses an independent miss. -/
theorem disclosure {X : Type} (w u f b : X → ℚ) (s : Finset X)
    (wn : ∀ x ∈ s, 0 ≤ w x) (total : ∑ x ∈ s, w x = 1)
    (un : ∀ x ∈ s, 0 ≤ u x) (miss : ∀ x ∈ s, u x ≤ 1 - f x)
    (sim : ∀ x ∈ s, u x ≤ b x) :
    (∑ x ∈ s, w x * u x)^2 ≤ ∑ x ∈ s, w x * (b x * (1 - f x)) := by
  let a := ∑ x ∈ s, w x * u x
  have pt : ∀ x ∈ s, 2*a*(w x * u x) ≤ w x * (b x * (1 - f x)) + w x * a^2 := by
    intro x hx
    have h := mul_le_mul (sim x hx) (miss x hx) (un x hx) ((un x hx).trans (sim x hx))
    have h' : 2*a*u x ≤ b x * (1 - f x) + a^2 := by nlinarith [sq_nonneg (a - u x)]
    linarith only [mul_le_mul_of_nonneg_left h' (wn x hx)]
  have h := sum_le_sum pt
  rw [← mul_sum, sum_add_distrib, ← sum_mul, total] at h
  change 2*a*a ≤ _ + 1*a^2 at h
  change a^2 ≤ _
  linarith only [h]

/-- Charge a final success missed at the base to adjacent independent comparisons. -/
theorem chain (f : ℕ → ℚ) (lo : ∀ i, 0 ≤ f i) (hi : ∀ i, f i ≤ 1) (n : ℕ) :
    f (n+1) * (1 - f 0) ≤ ∑ i ∈ range (n+1), f (i+1) * (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := mul_nonneg (mul_nonneg (lo (n+1)) (sub_nonneg.mpr (hi 0)))
      (sub_nonneg.mpr (hi (n+2)))
    have k := mul_nonneg (mul_nonneg (lo 0) (lo (n+2))) (sub_nonneg.mpr (hi (n+1)))
    linarith only [ih,h,k]

/-- Conditional on the public output, beta is the mean seeded success,
t the good planted mass solved, and v the success of one public pass. -/
theorem transport {C beta t v eBeta ePass : ℚ} (c : 0 ≤ C) (v0 : 0 ≤ v)
    (guess : t ≤ C * v) (seeded : 3/4 * beta ≤ eBeta + t)
    (passBound : v * (3/4 - t) ≤ ePass) :
    3/4 * beta ≤ eBeta + 4*C*ePass ∨ 1 ≤ 2*C*v := by
  by_cases h : t ≤ 1/2
  · left
    have small : v ≤ 4 * ePass := by
      linarith only [passBound,mul_nonneg v0 (sub_nonneg.mpr h)]
    linarith only [seeded,guess,mul_le_mul_of_nonneg_left small c]
  · right; linarith only [guess,h]

#print axioms disclosure
#print axioms chain
#print axioms transport
end Adjacent
