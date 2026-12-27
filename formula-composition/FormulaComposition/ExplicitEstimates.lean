module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Explicit

open Real

/-- The key and data block dimensions are fixed by n, before ε is chosen. -/
noncomputable def width (n : ℕ) := 5 * ⌈logb 2 n⌉₊
noncomputable def keyLength (n : ℕ) := n / (2 * width n)
noncomputable def blockLength (n : ℕ) := (n - keyLength n * width n) / width n
noncomputable def padding (n : ℕ) := n - keyLength n * width n - width n * blockLength n

theorem dimensions (n : ℕ) :
    keyLength n * width n + (width n * blockLength n + padding n) = n := by
  have ht : keyLength n * (2 * width n) ≤ n := Nat.div_mul_le_self _ _
  have hm : width n * blockLength n ≤ n - keyLength n * width n := Nat.mul_div_le _ _
  rw [show keyLength n * (2 * width n) = 2 * (keyLength n * width n) by ring] at ht
  unfold padding
  omega

theorem log_two_bounds : 1 / 2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [log_inv] at h
  constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem width_bounds {n : ℕ} (hl : 5 ≤ log n) :
    5 * log n ≤ (width n : ℝ) * log 2 ∧ (width n : ℝ) ≤ 12 * log n := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 ≤ logb 2 n := div_nonneg (by linarith) h2.le
  have hu := (Nat.ceil_lt_add_one hp)
  have hd := Nat.le_ceil (logb 2 n)
  change log n / log 2 ≤ (⌈logb 2 n⌉₊ : ℝ) at hd
  rw [div_le_iff₀ h2] at hd
  have he : logb 2 n ≤ 2 * log n := by
    rw [logb, div_le_iff₀ h2]
    nlinarith [log_two_bounds.1]
  unfold width
  push_cast
  constructor <;> linarith

/-- For large n, rounding the two block counts only costs O(log n) bits. -/
theorem split_bounds {n : ℕ} (hq : 1 ≤ width n) (hn : 64 * width n ≤ n) :
    1 ≤ keyLength n ∧ 16 ≤ blockLength n ∧
    n ≤ 3 * (width n * keyLength n) ∧ n ≤ 3 * (width n * blockLength n) ∧
    2 * keyLength n ≤ n := by
  let q := width n
  let t := keyLength n
  let m := blockLength n
  have hq0 : 0 < q := hq
  have ht : t * (2 * q) ≤ n := Nat.div_mul_le_self _ _
  have ht' : n < (t + 1) * (2 * q) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * q)).mp
    (Nat.lt_succ_self t)
  have hm : n - t * q < (m + 1) * q := (Nat.div_lt_iff_lt_mul hq0).mp (Nat.lt_succ_self m)
  rw [Nat.add_mul, Nat.one_mul] at ht' hm
  rw [show t * (2 * q) = 2 * (t * q) by ring] at ht ht'
  have hn' : 64 * q ≤ n := hn
  have ht0 : 1 ≤ t := by
    by_contra! h
    have : t = 0 := by omega
    rw [this, zero_mul] at ht'
    omega
  have hm0 : 16 ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_right q (show m ≤ 15 by omega)
    omega
  have hl := Nat.mul_le_mul_left t hq0
  rw [Nat.mul_one] at hl
  change 1 ≤ t ∧ 16 ≤ m ∧ n ≤ 3 * (q * t) ∧ n ≤ 3 * (q * m) ∧ 2 * t ≤ n
  rw [Nat.mul_comm q t, Nat.mul_comm q m]
  omega

/-- Converting the codimension bound into the required `1/n` bias. -/
theorem bch_bias_cost {q t h : ℕ} {n : ℝ} (hn : 0 < n) (hq : 5 * log n ≤ q * log 2)
    (ht : 2 * (t : ℝ) ≤ n) (hh : 10 * h ≤ q) :
    (2 : ℝ) ^ h * ((2 * (t : ℝ) - 2) / sqrt ((2 : ℝ) ^ q)) ≤ 1 / n := by
  have hh' : 10 * (h : ℝ) ≤ q := by exact_mod_cast hh
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have he : (2 : ℝ) ^ h * n ^ 2 ≤ sqrt ((2 : ℝ) ^ q) := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_sqrt (by positivity), log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hh' h2.le]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hn, one_mul]
  refine le_trans ?_ he
  have hle : 2 * (t : ℝ) - 2 ≤ n := by linarith
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hn.le

/-- Charge the entire union over subcubes, the padded forest family, and
the signed Johnson list to the key entropy. -/
theorem key_cost {q t h s d : ℕ} {n : ℝ} (hn : 0 < n) (hl : 256 ≤ log n)
    (hlarge : 1024 * log n ≤ n) (hq : 1 ≤ q) (hqu : (q : ℝ) ≤ 12 * log n)
    (ht : n ≤ 3 * ((q : ℝ) * t)) (hh : h ≤ q)
    (hs : (s : ℝ) ≤ n / (128 * log n * log (log n))) (hd : (d : ℝ) ≤ log n / 8) :
    (2 : ℝ) ^ q * 2 ^ q * (16 * q) ^ (s * d) * (2 ^ h / (1 / n)) / 2 ^ (q * t) ≤
      exp (-log n / 16) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hl0 : 0 < log n := by linarith
  have hl1 : 0 < log (log n) := log_pos (by linarith)
  have hℓ : log (16 * q) ≤ 2 * log (log n) := by
    rw [← Nat.cast_two, ← log_pow, log_le_log_iff (by positivity) (by positivity)]
    nlinarith
  have hf : (s : ℝ) * d * log (16 * q) ≤ n / 512 := by
    calc
      _ ≤ n / (128 * log n * log (log n)) * (log n / 8) * (2 * log (log n)) :=
        mul_le_mul (mul_le_mul hs hd (by positivity) (by positivity)) hℓ
          (log_nonneg (by
            have : (1 : ℝ) ≤ q := by exact_mod_cast hq
            linarith)) (by positivity)
      _ = _ := by field_simp; ring
  have h₂ := log_two_bounds
  have hh' : (h : ℝ) ≤ q := by exact_mod_cast hh
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp]
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_div one_ne_zero hn.ne']
  simp only [log_pow, log_one, Nat.cast_mul]
  have hcost := mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg q)
  have hmask := mul_le_mul_of_nonneg_left h₂.2 (Nat.cast_nonneg h)
  have hkey := mul_le_mul_of_nonneg_left h₂.1 (show 0 ≤ (q : ℝ) * t by positivity)
  linarith

end FormulaComposition.Explicit
