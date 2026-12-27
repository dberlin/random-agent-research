module

public import Thm6_Numerics

@[expose] public section
namespace SelectiveLookup
open Thm6

/-- At the simultaneous-pruning scales even one additional probe fits the
asymptotic allowance with a larger constant. This gives strict slack also
when the original probe budget is zero. -/
theorem theorem6ScopeStrict (β Ch : ℝ) (hβ₀ : 0 ≤ β) (hβ : β < 1 / 2) (hCh : 0 < Ch) :
    ∃ b₁ : ℕ, ∀ b ≥ b₁, ∀ r : ℕ, 20 * Real.logb 2 b ≤ r → (r : ℝ) ≤ b / 32 →
      ∀ a h : ℕ, a = ⌊(1 - 2 * β) * 2 ^ (b - r)⌋₊ * (b / 8) →
        (h : ℝ) ≤ Ch * 2 ^ (b - r) * Real.logb 2 b / (b : ℝ) ^ 4 →
        a < capH b ∧ (d1 2 b : ℝ) < (a : ℝ) - 2 * h := by
  obtain ⟨_, _, N, hN⟩ := theorem6Scope 1 zero_lt_one 1 zero_lt_one β hβ₀ hβ
    (Ch + 1) (by positivity)
  refine ⟨max N 2, ?_⟩
  intro b hb r hr hr' a h ha hh
  obtain ⟨hbN, hb₂⟩ := max_le_iff.mp hb
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb₂
  have hlog : 1 ≤ Real.logb 2 b := by
    have hle := Real.logb_le_logb_of_le (b := 2) one_lt_two two_pos hbR
    rwa [Real.logb_self_eq_one (by norm_num)] at hle
  have hrr : r ≤ b - r := by
    have : r + r ≤ b := by exact_mod_cast (show (r : ℝ) + r ≤ b by linarith)
    omega
  have hp : (b : ℝ)^4 ≤ (2 : ℝ)^(b-r) := by
    calc
      _ = (2 : ℝ)^(Real.logb 2 b * (4 : ℕ)) := by
        rw [Real.rpow_mul zero_le_two, Real.rpow_natCast,
          Real.rpow_logb two_pos (by norm_num) (by linarith)]
      _ ≤ (2 : ℝ)^r := by
        rw [← Real.rpow_natCast 2 r]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        push_cast
        linarith
      _ ≤ _ := pow_le_pow_right₀ one_le_two hrr
  have hp' := hp.trans (le_mul_of_one_le_right (by positivity) hlog)
  have hp0 : 0 < (b : ℝ)^4 := by positivity
  have hh' : ((h + 1 : ℕ) : ℝ) ≤ (Ch + 1) * 2 ^ (b-r) * Real.logb 2 b / (b : ℝ)^4 := by
    rw [le_div_iff₀ hp0] at hh ⊢
    push_cast
    linarith
  obtain ⟨hc, hd, -⟩ := hN b hbN r hr hr' a (h+1) ha hh'
  push_cast at hd
  exact ⟨hc, by linarith⟩

#print axioms theorem6ScopeStrict
end SelectiveLookup
