module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ThresholdCounting
open Finset

/-- First `n` odd terms, evaluated entirely over the rationals. -/
def arctanSum (x : ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range n, (-1) ^ k * x ^ (2*k+1) / ↑(2*k+1 : ℕ)

lemma arctanSum_error (x : ℚ) (hx : |x| ≤ 1 / 2) (n : ℕ) :
    |(arctanSum x n : ℝ) - Real.arctan x| ≤ (1 / 2 : ℝ) ^ n := by
  have h : |(x : ℝ)| ≤ 1 / 2 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr hx
  have hs := Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs]; linarith)
  have ht := norm_sub_le_of_geometric_bound_of_hasSum (C := 1 / 2)
    (r := 1 / 2) (by norm_num) (fun k => ?_) hs n
  · rw [Real.norm_eq_abs] at ht
    unfold arctanSum
    rw [Rat.cast_sum]
    push_cast at ht ⊢
    exact ht.trans_eq (by ring)
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ↑(2*k+1 : ℕ))]
    refine (div_le_self (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])).trans ?_
    rw [pow_succ, pow_mul, mul_comm]
    exact mul_le_mul h (pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg (x : ℝ)]) _)
      (by positivity) (by norm_num)

/-- Machin's identity, with a fixed linear truncation schedule. -/
def machin (p : ℕ) : ℚ :=
  16 * arctanSum 5⁻¹ (p+16) - 4 * arctanSum 239⁻¹ (p+16)

theorem machin_error (p : ℕ) : |(machin p : ℝ) - Real.pi| ≤ (1 / 2 : ℝ) ^ (p + 5) := by
  have h₁ := arctanSum_error 5⁻¹ (by norm_num) (p+16)
  have h₂ := arctanSum_error 239⁻¹ (by norm_num) (p+16)
  unfold machin
  push_cast at h₁ h₂ ⊢
  rw [abs_le, pow_add] at h₁ h₂ ⊢
  constructor <;> linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239,
    pow_pos (by norm_num : (0 : ℝ) < 1 / 2) p]
end ThresholdCounting
