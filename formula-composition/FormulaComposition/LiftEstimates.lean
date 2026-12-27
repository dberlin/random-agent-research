module

public import FormulaComposition.AmplificationEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Explicit

open Real

noncomputable def sizeConstant (C T : ℝ) := 1 / (10 ^ 16 * C ^ 2 * T)

noncomputable def target (n ε : ℝ) :=
  ε / log (2 / ε) ^ 2 * (n ^ 3 / (log n * log (log n)))

noncomputable def largeLog (C T : ℝ) := 10 ^ 16 * C ^ 2 * T

variable {C T n ε : ℝ}

theorem largeLog_bounds (hC : 1 ≤ C) (hT : 1 ≤ T) (hl : largeLog C T ≤ log n) :
    10 ^ 10 ≤ log n ∧ 1024 * C ≤ log n := by
  unfold largeLog at hl
  have hc : C ≤ C ^ 2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hT (show 0 ≤ 10 ^ 16 * C ^ 2 by positivity)
  constructor <;> linarith

private theorem growth (hl : 0 < log n) : (log n / 8) ^ 4 ≤ exp (log n / 2) := by
  have h : log n / 8 ≤ exp (log n / 8) := by linarith [add_one_le_exp (log n / 8)]
  refine (pow_le_pow_left₀ (by positivity) h 4).trans ?_
  rw [← exp_nat_mul, exp_le_exp]; push_cast; exact le_of_eq (by ring)

theorem enough_bits (hn : 0 < n) (hl : 10 ^ 10 ≤ log n) :
    1024 * log n ≤ n ∧ 128 * log n * log (log n) ≤ n := by
  have hl0 : 0 < log n := by linarith
  have hg := growth hl0
  have hn' : exp (log n / 2) ≤ n := (exp_le_exp.mpr (show log n / 2 ≤ log n by linarith)).trans_eq
    (exp_log hn)
  have hs : (10 : ℝ) ^ 10 * log n ≤ (log n)^2 := by nlinarith
  have hb : (10 : ℝ) ^ 10 ≤ (log n)^2 := by nlinarith
  have hh : (10 : ℝ) ^ 10 * (log n)^2 ≤ (log n)^4 := by
    rw [show (log n)^4 = (log n)^2 * (log n)^2 by ring]
    exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (log_le_self hl0.le) hl0.le
  constructor <;> linarith [sq_nonneg (log n)]

theorem enough_cutoff (hn : 0 < n) (hC : 1 ≤ C) (hT : 1 ≤ T) (hl : largeLog C T ≤ log n)
    (he : n ^ (-accuracyExponent C) ≤ ε) (hu : ε < 1 / 2) :
    8 * T ≤ ε * cutoff n ε C := by
  have h₁ := (largeLog_bounds hC hT hl).1
  have hl' : 256 ≤ log n := by linarith
  have hl0 : 0 < log n := by linarith
  have ht : 0 < log (log n) := log_pos (by linarith)
  have hε := (rpow_pos_of_pos hn (-accuracyExponent C)).trans_le he
  have hC0 : 0 < C := by linarith
  have hT0 : 0 < T := by linarith
  have hw : 0 < log (2 / ε) := log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hs : exp (-log n / 16) ≤ ε := (exponential_slack hn hl' hC he).trans (by linarith)
  have hw' : log (2 / ε) ≤ log n := by
    have hh := log_le_log (exp_pos _) hs
    rw [log_exp] at hh
    rw [log_div (by norm_num) hε.ne']
    linarith [log_two_bounds.2]
  have hεn : (log n / 8) ^ 4 ≤ ε * n := by
    refine (growth hl0).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs hn.le)
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (exp_pos _).ne' hn.ne',
      log_exp, log_exp]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cutoff_lower hn hl' hC hε hu) hε.le)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hh : log (log n) * log (2 / ε) ^ 2 ≤ log n * log n ^ 2 :=
    mul_le_mul (log_le_self hl0.le) (pow_le_pow_left₀ hw.le hw' 2) (sq_nonneg _) hl0.le
  have hb : 8 * T * (10 ^ 8 * C ^ 2) ≤ log n / 4096 := by
    unfold largeLog at hl
    linarith [show 0 ≤ C ^ 2 * T by positivity]
  calc
    _ = 8 * T * (10 ^ 8 * C ^ 2) * (log (log n) * log (2 / ε) ^ 2) := by ring
    _ ≤ (log n / 4096) * (log n * log n ^ 2) := mul_le_mul hb hh (by positivity) (by positivity)
    _ = (log n / 8) ^ 4 := by ring
    _ ≤ ε * n := hεn
    _ ≤ ε * (n * log n) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem shrinkage_error (hn : 0 < n) (hC : 1 ≤ C) (hT : 1 ≤ T) (hl : largeLog C T ≤ log n)
    (he : n ^ (-accuracyExponent C) ≤ ε) (hu : ε < 1 / 2)
    {P : ℝ} (hp : 0 ≤ P) (hp' : P ≤ 600 * log n / n) :
    let M := sizeConstant C T * target n ε
    T * (P ^ 2 * M + P * sqrt M) / cutoff n ε C ≤ ε / 4 := by
  let M := sizeConstant C T * target n ε
  have h₁ := (largeLog_bounds hC hT hl).1
  have hl' : 256 ≤ log n := by linarith
  have hl0 : 0 < log n := by linarith
  have ht : 0 < log (log n) := log_pos (by linarith)
  have hε := (rpow_pos_of_pos hn (-accuracyExponent C)).trans_le he
  have hC0 : 0 < C := by linarith
  have hT0 : 0 < T := by linarith
  have hw : 0 < log (2 / ε) := log_pos (by rw [lt_div_iff₀ hε]; linarith)
  have hM : 0 ≤ M := by unfold M sizeConstant target; positivity
  have hcut := cutoff_lower hn hl' hC hε hu
  have hcut0 : 0 < cutoff n ε C := lt_of_lt_of_le (by positivity) hcut
  have hquad : 16 * T * (P ^ 2 * M) ≤ ε * cutoff n ε C := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp hp' 2) hM) (by positivity)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcut hε.le)
    unfold M sizeConstant target
    field_simp
    norm_num
  have hlin : P * sqrt M ≤ P ^ 2 * M + 1 := by
    have hs : (P * sqrt M) ^ 2 = P ^ 2 * M := by rw [mul_pow, sq_sqrt hM]
    nlinarith [sq_nonneg (P * sqrt M - 1)]
  change T * (P ^ 2 * M + P * sqrt M) / cutoff n ε C ≤ ε / 4
  rw [div_le_iff₀ hcut0]
  linarith [mul_le_mul_of_nonneg_left hlin hT0.le, enough_cutoff hn hC hT hl he hu]

end FormulaComposition.Explicit
