module

public import Thm6B_Num

/-!
# Theorem 6, linear layers: the size parameter and the eventual inequalities

`wOf b = log₂ b / 40`, so `2^(40w) ≤ b < 2^(40w+40)`. `Big C₀ b` collects every
numerical inequality the four maps need; `big_eventually` shows it holds for all
large `b`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6B

open Finset

noncomputable section

/-- The size parameter: `b^(1/40)` up to a factor `2`, as a power of two. -/
def wOf (b : ℕ) : ℕ := Nat.log 2 b / 40

/-- All numerical facts used for the four maps. -/
structure Big (C₀ : ℝ) (b : ℕ) : Prop where
  lo : 2 ^ (40 * wOf b) ≤ b
  hi : b < 2 ^ (40 * wOf b + 40)
  w30 : 30 ≤ wOf b
  b20 : 100 * wOf b + 7 ≤ b / 20
  f1 : 3 + Real.log (C₀ + 1) + (150 * wOf b : ℕ) ≤ (2 : ℝ) ^ (40 * wOf b - 13)
  f2 : 3 + Real.log (C₀ + 1) + (b : ℝ) ≤ (2 : ℝ) ^ (b / 20 - 100 * wOf b - 7)
  f3 : 3 + Real.log (C₀ + 1) + (20 * wOf b : ℕ) ≤ (2 : ℝ) ^ (5 * wOf b - 13)
  f4 : 3 + Real.log (1 + 1) + (150 * wOf b : ℕ) ≤ (2 : ℝ) ^ (50 * wOf b - 11)
  f5 : 3 + Real.log (1 + 1) + (2 * wOf b : ℕ) ≤ (2 : ℝ) ^ (wOf b - 11)
  g1 : 2 ^ 47 * (C₀ + 1) ≤ (2 : ℝ) ^ (40 * wOf b)
  g2 : 2 ^ 47 * ((1 : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * wOf b)
  q1 : 2 ^ 19 * ((wOf b : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (wOf b)

theorem le_two_pow_sub (A : ℝ) (c w k : ℕ) (hc : 1 ≤ c) (hk : k ≤ w)
    (h : A * 2 ^ k ≤ 2 ^ w) : A ≤ (2 : ℝ) ^ (c * w - k) := by
  have h1 : (2 : ℝ) ^ w = 2 ^ (w - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h1] at h
  have h2 : A ≤ 2 ^ (w - k) := le_of_mul_le_mul_right h (by positivity)
  exact h2.trans (pow_le_pow_right₀ (by norm_num) (by
    have : w ≤ c * w := Nat.le_mul_of_pos_left w hc
    omega))

/-- A linear bound `A + c w ≤ 2^(c' w - k)` from `ev_pow_le`. -/
theorem lin_ev (A : ℝ) (hA : 0 ≤ A) (c c' k : ℕ) (hc' : 1 ≤ c') :
    ∃ W : ℕ, ∀ w ≥ W, A + (c * w : ℕ) ≤ (2 : ℝ) ^ (c' * w - k) := by
  obtain ⟨W, hW⟩ := ev_pow_le ((A + c) * 2 ^ k) 1
  refine ⟨max W k, fun w hw => ?_⟩
  apply le_two_pow_sub _ c' w k hc' (le_of_max_le_right hw)
  have h := hW w (le_of_max_le_left hw)
  rw [pow_one] at h
  refine le_trans ?_ h
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  push_cast
  have : A + c * w ≤ (A + c) * (w + 1) := by nlinarith
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  nlinarith

theorem big_eventually (C₀ : ℝ) (hC₀ : 0 < C₀) : ∃ b₀ : ℕ, ∀ b ≥ b₀, Big C₀ b := by
  set L := Real.log (C₀ + 1) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL2 : 0 ≤ Real.log (1 + 1 : ℝ) := Real.log_nonneg (by norm_num)
  obtain ⟨W1, hW1⟩ := lin_ev (3 + L) (by linarith) 150 40 13 (by norm_num)
  obtain ⟨W3, hW3⟩ := lin_ev (3 + L) (by linarith) 20 5 13 (by norm_num)
  obtain ⟨W4, hW4⟩ := lin_ev (3 + Real.log (1 + 1)) (by linarith) 150 50 11 (by norm_num)
  obtain ⟨W5, hW5⟩ := lin_ev (3 + Real.log (1 + 1)) (by linarith) 2 1 11 (by norm_num)
  obtain ⟨Wg, hWg⟩ := ev_pow_le (2 ^ 47 * (C₀ + 1)) 0
  obtain ⟨Wq, hWq⟩ := ev_pow_le (2 ^ 19) 2
  obtain ⟨Wb, hWb⟩ := ev_pow_le 4000 1
  obtain ⟨U, hU⟩ := ev_pow_le (82 + L) 1
  obtain ⟨W, hW1', hW3', hW4', hW5', hWg', hWq', hWb', hW30⟩ : ∃ W, W1 ≤ W ∧ W3 ≤ W ∧ W4 ≤ W ∧
      W5 ≤ W ∧ Wg ≤ W ∧ Wq ≤ W ∧ Wb ≤ W ∧ 30 ≤ W :=
    ⟨W1 + W3 + W4 + W5 + Wg + Wq + Wb + 30, by omega⟩
  refine ⟨max (2 ^ (40 * W)) (40 * U + 1), fun b hb => ?_⟩
  have hb1 : 2 ^ (40 * W) ≤ b := le_trans (le_max_left _ _) hb
  have hbU : 40 * U + 1 ≤ b := le_trans (le_max_right _ _) hb
  have hb0 : b ≠ 0 := by omega
  have hlog : 40 * W ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by norm_num) hb1
  obtain ⟨w, hwdef⟩ : ∃ w, wOf b = w := ⟨_, rfl⟩
  have hwlog : w = Nat.log 2 b / 40 := by rw [← hwdef]; rfl
  have hww : W ≤ w := by omega
  have hlo : 2 ^ (40 * w) ≤ b :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (Nat.pow_log_le_self 2 hb0)
  have hhi : b < 2 ^ (40 * w + 40) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) b)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hw30 : 30 ≤ w := by omega
  have hgw : 2 ^ 47 * (C₀ + 1) ≤ (2 : ℝ) ^ w := by
    have := hWg w (by omega)
    simpa using this
  have hbw : 40 * (100 * w + 9) ≤ b := by
    have h := hWb w (by omega)
    have h2 : (2 : ℝ) ^ w ≤ 2 ^ (40 * w) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (40 * w) ≤ (b : ℝ) := by exact_mod_cast hlo
    rw [pow_one] at h
    have h4 : (40 : ℝ) * (100 * w + 9) ≤ b := by linarith
    have h5 : ((40 * (100 * w + 9) : ℕ) : ℝ) ≤ b := by push_cast; exact h4
    exact Nat.cast_le.mp h5
  have hb40 : U ≤ b / 40 := by omega
  refine ⟨by rw [hwdef]; exact hlo, by rw [hwdef]; exact hhi, by rw [hwdef]; exact hw30,
    by rw [hwdef]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hwdef]
  · exact hW1 w (by omega)
  · -- f2
    have h := hU (b / 40) hb40
    rw [pow_one] at h
    have hexp : b / 40 ≤ b / 20 - 100 * w - 7 := by omega
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hexp)
    refine le_trans ?_ h
    have hb' : (b : ℝ) ≤ 40 * ((b / 40 : ℕ) : ℝ) + 39 := by
      have : b ≤ 40 * (b / 40) + 39 := by omega
      exact_mod_cast this
    have hu : (0 : ℝ) ≤ ((b / 40 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hLu : 0 ≤ L * ((b / 40 : ℕ) : ℝ) := mul_nonneg hL0 hu
    linarith
  · exact hW3 w (by omega)
  · exact hW4 w (by omega)
  · simpa using hW5 w (by omega)
  · exact hgw.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have h : (2 : ℝ) ^ 47 * (1 + 1) = 2 ^ 48 := by norm_num
    rw [h]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact hWq w (by omega)

end

end Thm6B

end SelectiveLookup
