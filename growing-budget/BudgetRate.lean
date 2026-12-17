module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace GrowingBudget
open Real Filter

def D (K : ℝ) : ℕ := 2^14 * ⌈K+1⌉₊
def depth (K : ℝ) : ℕ := 8 * ⌈log (D K) / log 2⌉₊
def cap (K : ℝ) : ℕ := 128 * D K * (depth K + 1)^2

/-- `2^(2^(15H))` written with real exponentials to keep kernel reduction
independent of the magnitude of the tower. -/
def tower (K : ℝ) := exp (exp (15 * (cap K : ℝ) * log 2) * log 2)

theorem half_le_log_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

theorem log_two_le : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem cap_bound {K L : ℝ} (hk : 1 ≤ K) (hkl : K ≤ L) (hl : 1 ≤ log L) :
    (cap K : ℝ) ≤ 10^12 * K * (log L)^2 := by
  have hkp : 0 < K := by linarith
  have dk : (D K : ℝ) ≤ 2^16 * K := by
    unfold D
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ K+1 by linarith)]
  have dpos : 0 < (D K : ℝ) := by
    unfold D
    positivity
  have ld := log_le_log dpos dk
  rw [log_mul (by norm_num) hkp.ne', log_pow] at ld
  norm_num at ld
  have bound : log (D K) / log 2 ≤ 34 * log L := by
    rw [div_le_iff₀ (by positivity : 0 < log 2)]
    nlinarith only [ld, log_two_le, log_le_log hkp hkl, hl,
      mul_le_mul_of_nonneg_left half_le_log_two (show 0 ≤ log L by linarith)]
  have z : 0 ≤ log (D K) / log 2 := div_nonneg (log_natCast_nonneg _) (by positivity)
  have d : (depth K : ℝ) + 1 ≤ 300 * log L := by
    unfold depth
    push_cast
    linarith [Nat.ceil_lt_add_one z]
  unfold cap
  push_cast
  calc
    _ ≤ 128 * (2^16*K) * (300*log L)^2 := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg hkp.le (sq_nonneg (log L))]

/-- The polynomial overhead costs only a constant after two logs. -/
theorem invert_tower {n C K : ℝ} (hn : 1 < n) (hc : 0 < C)
    (hlarge : 4 * log (4*C) ≤ log n) (budget : n ≤ tower K * (C * log n)) :
    log (log n) ≤ 1 + 15 * cap K := by
  have hp := log_pos hn
  have hn' : 0 < n := by linarith
  have a := log_le_log hn' budget
  unfold tower at a
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp,
    log_mul hc.ne' hp.ne'] at a
  have l := log_le_sub_one_of_pos (show 0 < log n / 4 by positivity)
  rw [log_div hp.ne' (by norm_num)] at l
  rw [log_mul (by norm_num) hc.ne'] at hlarge
  have b : log n ≤ 2 * exp (15 * (cap K : ℝ) * log 2) := by
    nlinarith only [a, l, hlarge, mul_le_mul_of_nonneg_left log_two_le
      (exp_pos (15 * (cap K : ℝ) * log 2)).le]
  have c := log_le_log hp b
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at c
  nlinarith only [c, log_two_le, mul_le_mul_of_nonneg_left log_two_le
    (Nat.cast_nonneg (α := ℝ) (cap K))]

/-- Natural logs in the final Ω-rate, with `n` the full bit length. -/
def timeScale (n : ℝ) := n * log (log n) / (log (log (log n)))^2

def rateConstant : ℝ := 1 / 10^14

theorem rateConstant_pos : 0 < rateConstant := by unfold rateConstant; norm_num

/-- Uniform in the actual deadline, including the small-deadline case
`T ≤ m`. No estimate on `K` is assumed. -/
theorem invert_budget (C : ℝ) (hc : 0 < C) :
    ∀ᶠ m : ℕ in atTop, ∀ T : ℝ,
      (m:ℝ)+1 ≤ tower (max 1 (T / m)) * (C * log (m+1)) →
      rateConstant * timeScale (m+1) ≤ T := by
  have h₀ : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have h₁ := Real.tendsto_log_atTop.comp h₀
  have h₂ := Real.tendsto_log_atTop.comp h₁
  have h₃ := Real.tendsto_log_atTop.comp h₂
  filter_upwards [eventually_ge_atTop 1, h₁.eventually (eventually_ge_atTop (4 * log (4*C))),
    h₂.eventually (eventually_gt_atTop (2 + 15 * (cap 1 : ℝ))),
    h₃.eventually (eventually_ge_atTop 1)] with m hm hlarge hbig hu T hbudget
  let n : ℝ := m + 1
  let L := log (log n)
  change 2 + 15 * (cap 1 : ℝ) < L at hbig
  change 1 ≤ log L at hu
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : 0 < (m:ℝ) := by linarith
  have hn : 1 < n := by unfold n; linarith
  have h := invert_tower hn hc hlarge hbudget
  change L ≤ 1 + 15 * (cap _ : ℝ) at h
  have hk : 1 ≤ T / m := by
    by_contra! he
    rw [max_eq_left he.le] at h
    linarith
  rw [max_eq_right hk] at h
  have hL : 2 ≤ L := by linarith [Nat.cast_nonneg (α := ℝ) (cap 1)]
  have key : L ≤ 5 * 10^13 * (T / m) * (log L)^2 := by
    rcases le_total (T/m) L with hkl | hkl
    · linarith only [h, hL, cap_bound hk hkl hu]
    · have u2 : 1 ≤ (log L)^2 := by nlinarith
      nlinarith only [hL, hkl, mul_le_mul_of_nonneg_left u2 (show 0 ≤ T / m by linarith)]
  have scale := mul_le_mul_of_nonneg_left key hp.le
  have cancel : (m:ℝ) * (5 * 10^13 * (T/m) * (log L)^2) = 5 * 10^13 * T * (log L)^2 := by
    field_simp
  rw [cancel] at scale
  change 1 / 10^14 * (n * L / (log L)^2) ≤ T
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (log L)^2)]
  unfold n
  nlinarith only [scale, mul_le_mul_of_nonneg_right hm' (show 0 ≤ L by linarith)]

#print axioms invert_tower
#print axioms invert_budget
end GrowingBudget
