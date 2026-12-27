module

public import FormulaComposition.ExplicitEstimates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Explicit

open Real

/-- Uniformity in ε: the number of majority votes is independent of n once
ε is fixed. Rounding up to the next integer costs at most one additional vote. -/
noncomputable def votes (ε : ℝ) := ⌈20 * log (2 / ε)⌉₊
noncomputable def accuracyExponent (C : ℝ) := 1 / (1024 * C)
noncomputable def portDegree (n ε : ℝ) := log n / (16 * (votes ε : ℝ))
noncomputable def clusterWidth (n : ℝ) := ⌊n / (128 * log n * log (log n))⌋₊
noncomputable def cutoff (n ε C : ℝ) :=
  portDegree n ε ^ 2 * (clusterWidth n + 1 : ℝ) / (6 * C ^ 2)

variable {n ε C : ℝ}

theorem accuracy_positive (hC : 1 ≤ C) : 0 < accuracyExponent C := by
  have : 0 < C := by linarith
  unfold accuracyExponent; positivity

theorem votes_bounds (hε : 0 < ε) (hu : ε < 1 / 2) :
    1 ≤ votes ε ∧ 20 * log (2 / ε) ≤ (votes ε : ℝ) ∧ (votes ε : ℝ) ≤ 21 * log (2 / ε) := by
  have hh : 1 ≤ log (2 / ε) := by
    have h₄ : log (2 ^ 2) ≤ log (2 / ε) :=
      log_le_log (by norm_num) ((le_div_iff₀ hε).mpr (by linarith))
    rw [log_pow] at h₄
    norm_num at h₄
    linarith [log_two_bounds.1]
  have hd := Nat.le_ceil (20 * log (2 / ε))
  have ht := Nat.ceil_lt_add_one (show 0 ≤ 20 * log (2 / ε) by linarith)
  unfold votes
  exact ⟨by exact_mod_cast (show (1 : ℝ) ≤ ⌈20 * log (2 / ε)⌉₊ by linarith), hd, by linarith⟩

theorem degree_bounds (hn : 0 < n) (hl : 1024 * C ≤ log n) (hC : 1 ≤ C)
    (he : n ^ (-accuracyExponent C) ≤ ε) (hu : ε < 1 / 2) :
    C ≤ portDegree n ε ∧ (votes ε : ℝ) * portDegree n ε = log n / 16 := by
  have hC0 : 0 < C := by linarith
  have hε := (rpow_pos_of_pos hn (-accuracyExponent C)).trans_le he
  obtain ⟨hr, _, hr'⟩ := votes_bounds hε hu
  have hr0 : (0 : ℝ) < votes ε := Nat.cast_pos.mpr hr
  have hh := log_le_log (rpow_pos_of_pos hn _) he
  rw [log_rpow hn] at hh
  unfold accuracyExponent at hh
  rw [log_div (by norm_num) hε.ne'] at hr'
  have h₁ : C * log 2 ≤ C := mul_le_of_le_one_right hC0.le log_two_bounds.2
  have h₂ : -log n / 1024 ≤ C * log ε := by
    convert mul_le_mul_of_nonneg_left hh hC0.le using 1
    field_simp
  unfold portDegree
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hr' hC0.le]
  · field_simp

theorem exponential_slack (hn : 0 < n) (hl : 256 ≤ log n) (hC : 1 ≤ C)
    (he : n ^ (-accuracyExponent C) ≤ ε) : exp (-log n / 16) ≤ ε / 8 := by
  have hC0 : 0 < C := by linarith
  have hα : accuracyExponent C ≤ 1 / 1024 := by
    unfold accuracyExponent
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  apply le_trans _ (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 8))
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by norm_num), log_exp, log_rpow hn]
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8),
    mul_le_mul_of_nonneg_right hα (show 0 ≤ log n by linarith)]

theorem amplification_error (hε : 0 < ε) (hu : ε < 1 / 2) :
    2 * (4 / 5 : ℝ) ^ votes ε ≤ ε / 8 := by
  obtain ⟨_, hr, _⟩ := votes_bounds hε hu
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_pow, log_div hε.ne' (by norm_num)]
  rw [log_div (by norm_num) hε.ne'] at hr
  have hlog : log ε ≤ -log 2 := by
    rw [← log_inv]
    exact log_le_log hε (by linarith)
  have h8 : log 8 = 3 * log 2 := by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have hbase := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 5)
  linarith [log_two_bounds.1, mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (votes ε))]

theorem mass_error (hn : 0 < n) (hl : 256 ≤ log n)
    (hd : 1 ≤ portDegree n ε) (hr : (votes ε : ℝ) * portDegree n ε = log n / 16) :
    (1 + exp (portDegree n ε)) ^ votes ε * sqrt (2 / n) ≤ exp (-log n / 16) := by
  have he : log (1 + exp (portDegree n ε)) ≤ 2 * portDegree n ε := by
    have h := one_le_exp (show 0 ≤ portDegree n ε by linarith)
    have ht := log_le_log (show 0 < 1 + exp (portDegree n ε) by positivity)
      (show 1 + exp (portDegree n ε) ≤ 2 * exp (portDegree n ε) by linarith)
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at ht
    linarith [log_two_bounds.2]
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_sqrt (by positivity), log_div (by norm_num) hn.ne', log_exp]
  linarith [log_two_bounds.2, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (votes ε))]

/-- A uniform lower bound on the admissible size after restriction. -/
theorem cutoff_lower (hn : 0 < n) (hl : 256 ≤ log n) (hC : 1 ≤ C)
    (hε : 0 < ε) (hu : ε < 1 / 2) :
    n * log n / (10 ^ 8 * C ^ 2 * log (log n) * log (2 / ε) ^ 2) ≤ cutoff n ε C := by
  have hC0 : 0 < C := by linarith
  have hl0 : 0 < log n := by linarith
  have ht : 0 < log (log n) := log_pos (by linarith)
  obtain ⟨hr, _, hr'⟩ := votes_bounds hε hu
  have hr0 : (0 : ℝ) < votes ε := Nat.cast_pos.mpr hr
  have hw : 0 < log (2 / ε) := by linarith
  have hs : n / (128 * log n * log (log n)) ≤ (clusterWidth n : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  unfold cutoff portDegree
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (sq_nonneg _)) (by positivity : 0 ≤ 6 * C ^ 2))
  have hpow := pow_le_pow_left₀ hr0.le hr' 2
  field_simp
  nlinarith [sq_nonneg (log (2 / ε))]

end FormulaComposition.Explicit
