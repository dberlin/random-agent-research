module

public import FormulaComposition.IndependentBlocks
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Blocks

open Real

variable {s k m r : ℕ} {τ q δ a N : ℝ}

theorem rounded_groups (hs : 1 ≤ s) (ht : 0 < τ) (ht' : τ < 1)
    (hk : 6 * (s : ℝ) / τ ≤ k) :
    ∃ m r : ℕ, (Nonempty (Fin m × Fin s ↪ Fin k)) ∧ 1 ≤ r ∧ m ≤ k ∧
      (1 - τ) * k ≤ ((r - 1) * s : ℕ) ∧ τ / (2 * s) * k ≤ (m : ℝ) - r := by
  let m := k / s
  let r := ⌊(1 - τ) * k / s⌋₊ + 2
  have hs' : (0 : ℝ) < s := by positivity
  have hm : m * s ≤ k := Nat.div_mul_le_self _ _
  have hm' : k < (m + 1) * s := by
    have hd := Nat.mod_add_div k s
    have hp := Nat.mod_lt k (show 0 < s by omega)
    unfold m
    rw [add_mul, one_mul, Nat.mul_comm (k / s)]
    omega
  have he : Nonempty (Fin m × Fin s ↪ Fin k) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using hm
  refine ⟨m, r, he, by unfold r; omega, Nat.div_le_self _ _, ?_, ?_⟩
  · have hh := Nat.lt_floor_add_one ((1 - τ) * k / s)
    unfold r
    rw [show ∀ n : ℕ, n + 2 - 1 = n + 1 by omega]
    push_cast
    exact ((div_lt_iff₀ hs').mp hh).le
  · have hn : 0 ≤ (1 - τ) * k / s := by have := sub_pos.mpr ht'; positivity
    have hf := (le_div_iff₀ hs').mp (Nat.floor_le hn)
    have hu : (k : ℝ) < (m + 1) * (s : ℝ) := by exact_mod_cast hm'
    have h6 := (div_le_iff₀ ht).mp hk
    unfold r
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

theorem group_rate (hs : 1 ≤ s) (ht : 0 < τ) (ha : 0 < a)
    (hN : 4 * s / (a * τ) ≤ N) (hm : m ≤ k)
    (hr : τ / (2 * s) * k ≤ (m : ℝ) - r) :
    exp (m - a * N * (m - (r : ℝ))) ≤ exp (-(a * τ / (4 * s)) * k * N) := by
  have hk : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hp := (div_le_iff₀ (by positivity)).mp hN
  have hn : 0 ≤ N := le_trans (by positivity) hN
  have hx : 1 ≤ a * τ / (4 * s) * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have he : a * N * (τ / (2 * s) * k) = 2 * (a * τ / (4 * s) * N) * k := by ring
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hr (mul_nonneg ha.le hn),
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) k)]

theorem face_rate (hq : 0 < q) (hq' : q ≤ 1) (hd : δ < 1) (ht : τ ≤ δ)
    (hk : 8 / (q * ((1 - δ) * log 2) ^ 2) ≤ k)
    (hm : m ≤ k) (hr : (1 - τ) * k ≤ ((r - 1) * s : ℕ)) :
    m * (1 - q) ^ (2 ^ ((r - 1) * s) : ℕ) ≤
      exp (-(q / 2) * (2 : ℝ) ^ ((1 - δ) * k)) := by
  let b := (1 - δ) * log 2
  have hb : 0 < b := mul_pos (sub_pos.mpr hd) (log_pos (by norm_num))
  have hn : (k : ℝ) ≤ q / 2 * (2 : ℝ) ^ ((1 - δ) * k) := by
    have h8 : 8 ≤ k * (q * b ^ 2) := (div_le_iff₀ (by change 0 < q * b ^ 2; positivity)).mp hk
    have hh : (b * k / 2) ^ 2 ≤ exp (b * k) := by
      rw [show b * k = b * k / 2 + b * k / 2 by ring, exp_add]
      have hl : b * k / 2 ≤ exp (b * k / 2) := by linarith [add_one_le_exp (b * k / 2)]
      nlinarith [mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ b * k / 2) hl]
    rw [rpow_def_of_pos (by norm_num), show log 2 * ((1 - δ) * k) = b * k by unfold b; ring]
    linarith [mul_le_mul_of_nonneg_left hh hq.le,
      mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg (α := ℝ) k)]
  have hv : (2 : ℝ) ^ ((1 - δ) * k) ≤ (2 : ℝ) ^ ((r - 1) * s : ℕ) := by
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num)
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left ht _) (Nat.cast_nonneg _)).trans hr)
  have hw : (1 - q) ^ (2 ^ ((r - 1) * s) : ℕ) ≤ exp (-q) ^ (2 ^ ((r - 1) * s) : ℕ) :=
    pow_le_pow_left₀ (sub_nonneg.mpr hq') (by linarith [add_one_le_exp (-q)]) _
  have hme : (m : ℝ) ≤ exp k := by
    linarith [show (m : ℝ) ≤ k by exact_mod_cast hm, add_one_le_exp (k : ℝ)]
  refine (mul_le_mul hme hw (pow_nonneg (sub_nonneg.mpr hq') _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hv hq.le]

end FormulaComposition.Blocks
