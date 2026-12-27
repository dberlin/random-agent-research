module

public import Mathlib

/-!
# Theorem 12: generic asymptotic helpers

`ev_rpow_le_two_pow`: `K b^s ≤ 2^(c b)` eventually (any real `s`, `c > 0`).
`ev_log_le_rpow`: `K (1 + log b) ≤ b^r` eventually (`r > 0`).
`ev_const_le_rpow`: `K ≤ b^r` eventually (`r > 0`).
`ev_and`: combining two eventual statements.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm12

open Asymptotics Filter

/-- Real powers are eventually below exponentials. -/
theorem ev_rpow_le_two_pow (s K c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ b ≥ N, K * (b : ℝ) ^ s ≤ (2 : ℝ) ^ (c * (b : ℝ)) := by
  have h := (isLittleO_rpow_exp_pos_mul_atTop s (mul_pos hc (Real.log_pos one_lt_two))).bound
    (show 0 < 1 / (|K| + 1) by positivity)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h'
  refine ⟨N, fun b hb => ?_⟩
  have h1 := hN b hb
  have hbs : 0 ≤ (b : ℝ) ^ s := Real.rpow_nonneg (Nat.cast_nonneg b) s
  rw [Real.norm_of_nonneg hbs, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have e : (2 : ℝ) ^ (c * (b : ℝ)) = Real.exp (c * Real.log 2 * b) := by
    rw [Real.rpow_def_of_pos two_pos]
    ring_nf
  rw [e]
  have hK : K ≤ |K| + 1 := (le_abs_self K).trans (by linarith)
  have hK0 : 0 < |K| + 1 := by positivity
  calc K * (b : ℝ) ^ s ≤ (|K| + 1) * (b : ℝ) ^ s := mul_le_mul_of_nonneg_right hK hbs
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * Real.exp (c * Real.log 2 * b)) :=
      mul_le_mul_of_nonneg_left h1 hK0.le
    _ = Real.exp (c * Real.log 2 * b) := by field_simp

/-- Logarithms are eventually below positive powers. -/
theorem ev_log_le_rpow (r K : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ b ≥ N, K * (1 + Real.log b) ≤ (b : ℝ) ^ r := by
  have hlo : (fun x : ℝ => 1 + Real.log x) =o[atTop] fun x => x ^ r := by
    refine IsLittleO.add ?_ (isLittleO_log_rpow_atTop hr)
    refine (isLittleO_const_left.mpr (Or.inr ?_))
    exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hr)
  have h := hlo.bound (show 0 < 1 / (|K| + 1) by positivity)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  have h'' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h'.and h'')
  refine ⟨N, fun b hb => ?_⟩
  obtain ⟨h1, hb1⟩ := hN b hb
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hbs : 0 ≤ (b : ℝ) ^ r := Real.rpow_nonneg (Nat.cast_nonneg b) r
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hbs] at h1
  have hK : K ≤ |K| + 1 := (le_abs_self K).trans (by linarith)
  have hK0 : 0 < |K| + 1 := by positivity
  calc K * (1 + Real.log b) ≤ (|K| + 1) * (1 + Real.log b) :=
        mul_le_mul_of_nonneg_right hK (by linarith)
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * (b : ℝ) ^ r) := mul_le_mul_of_nonneg_left h1 hK0.le
    _ = (b : ℝ) ^ r := by field_simp

/-- Positive powers are eventually above any constant. -/
theorem ev_const_le_rpow (r K : ℝ) (hr : 0 < r) : ∃ N : ℕ, ∀ b ≥ N, K ≤ (b : ℝ) ^ r := by
  obtain ⟨N, hN⟩ := ev_log_le_rpow r (|K| + 1) hr
  refine ⟨N + 1, fun b hb => ?_⟩
  have h := hN b (by omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hlog : 0 ≤ Real.log b := Real.log_nonneg hb1
  have : K ≤ (|K| + 1) * (1 + Real.log b) := by
    have h2 : (|K| + 1) * 1 ≤ (|K| + 1) * (1 + Real.log b) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := le_abs_self K
    linarith
  linarith

/-- Two eventual statements hold together eventually. -/
theorem ev_and {P Q : ℕ → Prop} (hP : ∃ N : ℕ, ∀ b ≥ N, P b) (hQ : ∃ N : ℕ, ∀ b ≥ N, Q b) :
    ∃ N : ℕ, ∀ b ≥ N, P b ∧ Q b := by
  obtain ⟨N₁, h₁⟩ := hP
  obtain ⟨N₂, h₂⟩ := hQ
  exact ⟨max N₁ N₂, fun b hb => ⟨h₁ b (le_of_max_le_left hb), h₂ b (le_of_max_le_right hb)⟩⟩

end Thm12

end SelectiveLookup
