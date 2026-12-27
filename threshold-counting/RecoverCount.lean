module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Counting the walks

The number of words `p^(2t)` is `t^{O(t)}` times a polynomial in the pool size: with
`p ≤ 2 P + 2`, `P = 16 t² ⌈log₂(M+1)⌉`, one has `(p p)^t ≤ ((t+2)^(t+1))^22 · 2(M+1)`.
The logarithm is absorbed through `L^j ≤ 2^j j! 2^L` (from `x^j / j! ≤ e^x` at `x = L/2`).
-/

namespace ThresholdCounting.Recover

open Nat in
lemma log_pow_le (L j : ℕ) : L ^ j ≤ 2 ^ j * j ! * 2 ^ L := by
  have hx : (0 : ℝ) ≤ (L : ℝ) / 2 := by positivity
  have h1 := Real.pow_div_factorial_le_exp ((L : ℝ) / 2) hx j
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h3 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h4 := Real.exp_one_lt_three
    nlinarith [Real.exp_pos (1 / 2)]
  have h2 : Real.exp ((L : ℝ) / 2) ≤ 2 ^ L := by
    rw [show (L : ℝ) / 2 = L * (1 / 2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he L
  have hf : (0 : ℝ) < (j ! : ℝ) := by exact_mod_cast Nat.factorial_pos j
  rw [div_le_iff₀ hf] at h1
  have key : (L : ℝ) ^ j ≤ 2 ^ j * j ! * 2 ^ L := by
    calc (L : ℝ) ^ j = 2 ^ j * ((L : ℝ) / 2) ^ j := by rw [div_pow]; field_simp
      _ ≤ 2 ^ j * (Real.exp ((L : ℝ) / 2) * j !) := by gcongr
      _ ≤ 2 ^ j * (2 ^ L * j !) := by gcongr
      _ = 2 ^ j * j ! * 2 ^ L := by ring
  exact_mod_cast key

open Nat in
/-- The walk count. -/
theorem word_count_le (t M q : ℕ)
    (hq : q ≤ 2 * (16 * t ^ 2 * Nat.clog 2 (M + 1)) + 2) :
    (q * q) ^ t ≤ ((t + 2) ^ (t + 1)) ^ 22 * (2 * (M + 1)) := by
  rcases Nat.eq_zero_or_pos t with h0 | ht
  · subst h0; simp; omega
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · subst hM0
    simp only [zero_add, Nat.clog_one_right, mul_zero] at hq
    calc (q * q) ^ t ≤ (2 ^ 2) ^ t := Nat.pow_le_pow_left (by nlinarith) _
      _ = 2 ^ (2 * t) := by rw [← pow_mul]
      _ ≤ (t + 2) ^ (2 * t) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (t + 2) ^ ((t + 1) * 22) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = ((t + 2) ^ (t + 1)) ^ 22 * 1 := by rw [pow_mul, mul_one]
      _ ≤ ((t + 2) ^ (t + 1)) ^ 22 * (2 * (0 + 1)) := Nat.mul_le_mul_left _ (by norm_num)
  set L := Nat.clog 2 (M + 1) with hL
  have hL1 : 1 ≤ L := Nat.clog_pos (by norm_num) (by omega)
  have hq' : q ≤ 34 * t ^ 2 * L := by
    have : 1 ≤ t ^ 2 * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have h2L : 2 ^ L ≤ 2 * (M + 1) := by
    have := Nat.pow_pred_clog_lt_self 2 (show 1 < M + 1 by omega)
    rw [← hL, Nat.pred_eq_sub_one] at this
    calc 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
      _ ≤ 2 * (M + 1) := by omega
  have hlog := log_pow_le L (2 * t)
  have hfac : (2 * t) ! ≤ (2 * t) ^ (2 * t) := Nat.factorial_le_pow _
  have hT : 2 ≤ t + 2 := by omega
  -- each factor is a power of `t + 2`
  have f1 : 34 ^ (2 * t) ≤ (t + 2) ^ (12 * t) := by
    calc 34 ^ (2 * t) ≤ (2 ^ 6) ^ (2 * t) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (12 * t) := by rw [← pow_mul]; ring_nf
      _ ≤ (t + 2) ^ (12 * t) := Nat.pow_le_pow_left hT _
  have f2 : (t ^ 2) ^ (2 * t) ≤ (t + 2) ^ (4 * t) := by
    rw [← pow_mul]
    calc t ^ (2 * (2 * t)) ≤ (t + 2) ^ (2 * (2 * t)) := Nat.pow_le_pow_left (by omega) _
      _ = (t + 2) ^ (4 * t) := by ring_nf
  have f3 : 2 ^ (2 * t) ≤ (t + 2) ^ (2 * t) := Nat.pow_le_pow_left hT _
  have f4 : (2 * t) ^ (2 * t) ≤ (t + 2) ^ (4 * t) := by
    calc (2 * t) ^ (2 * t) ≤ ((t + 2) ^ 2) ^ (2 * t) := Nat.pow_le_pow_left (by nlinarith) _
      _ = (t + 2) ^ (4 * t) := by rw [← pow_mul]; ring_nf
  have hprod : 34 ^ (2 * t) * (t ^ 2) ^ (2 * t) * (2 ^ (2 * t) * (2 * t) ^ (2 * t)) ≤
      ((t + 2) ^ (t + 1)) ^ 22 := by
    calc 34 ^ (2 * t) * (t ^ 2) ^ (2 * t) * (2 ^ (2 * t) * (2 * t) ^ (2 * t))
        ≤ (t + 2) ^ (12 * t) * (t + 2) ^ (4 * t) * ((t + 2) ^ (2 * t) * (t + 2) ^ (4 * t)) := by
          gcongr
      _ = (t + 2) ^ (22 * t) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ (t + 2) ^ ((t + 1) * 22) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ = ((t + 2) ^ (t + 1)) ^ 22 := by rw [pow_mul]
  calc (q * q) ^ t = q ^ (2 * t) := by rw [← sq, ← pow_mul]
    _ ≤ (34 * t ^ 2 * L) ^ (2 * t) := Nat.pow_le_pow_left hq' _
    _ = 34 ^ (2 * t) * (t ^ 2) ^ (2 * t) * L ^ (2 * t) := by rw [mul_pow, mul_pow]
    _ ≤ 34 ^ (2 * t) * (t ^ 2) ^ (2 * t) * (2 ^ (2 * t) * (2 * t) ^ (2 * t) * (2 * (M + 1))) := by
        gcongr
        calc L ^ (2 * t) ≤ 2 ^ (2 * t) * (2 * t) ! * 2 ^ L := hlog
          _ ≤ 2 ^ (2 * t) * (2 * t) ^ (2 * t) * (2 * (M + 1)) := by gcongr
    _ = (34 ^ (2 * t) * (t ^ 2) ^ (2 * t) * (2 ^ (2 * t) * (2 * t) ^ (2 * t))) * (2 * (M + 1)) := by
        ring
    _ ≤ ((t + 2) ^ (t + 1)) ^ 22 * (2 * (M + 1)) := Nat.mul_le_mul_right _ hprod

end ThresholdCounting.Recover
