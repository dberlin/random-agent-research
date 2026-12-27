module

public import ThreeSAT
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace ThreeSAT
noncomputable section
open Filter Real
open scoped Topology

private theorem log_length_bounds {w : ℕ} (hw : 2 ≤ w) :
    (w : ℝ) ≤ logb 2 (length w) ∧ logb 2 (length w) ≤ w + (logb 2 6 + logb 2 w) := by
  have two : (1 : ℝ) < 2 := by norm_num
  have pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have large := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have low : 2^w ≤ length w := by
    unfold length clauses
    exact le_trans (by omega : 2^w ≤ 3*(2^w-1)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))
  have high : length w ≤ 2^w * (6*w) := by
    calc
      _ ≤ 3*2^w*(2*w) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by omega)
      _ = _ := by ring
  have lo : (2 : ℝ)^w ≤ length w := by exact_mod_cast low
  have hi : (length w : ℝ) ≤ 2^w * (6*w) := by exact_mod_cast high
  have len : 0 < (length w : ℝ) := lt_of_lt_of_le (by positivity) lo
  have p := logb_le_logb_of_le two (by positivity) lo
  have q := logb_le_logb_of_le two len hi
  rw [logb_pow, logb_self_eq_one two, mul_one] at p
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one two, mul_one,
    logb_mul (by norm_num) pos.ne'] at q
  exact ⟨p,q⟩

private theorem length_ratio : Tendsto (fun w : ℕ => logb 2 (length w) / w) atTop (𝓝 1) := by
  have top : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have small : Tendsto (fun w : ℕ => logb 2 w / w) atTop (𝓝 0) := by
    simpa using! (tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp top
  have hi : Tendsto (fun w : ℕ => 1 + (logb 2 6 + logb 2 w) / w) atTop (𝓝 1) := by
    simpa only [add_div, zero_add, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (((tendsto_const_nhds (x := logb 2 6)).div_atTop top).add small)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    exact (one_le_div pos).mpr (log_length_bounds hw).1
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    simpa [add_div, pos.ne'] using div_le_div_of_nonneg_right (log_length_bounds hw).2 pos.le

private theorem clog_ratio : Tendsto (fun w : ℕ => (Nat.clog 2 w : ℝ) / logb 2 w) atTop (𝓝 1) := by
  have top := (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun w : ℕ => 1 + 1 / logb 2 w) atTop (𝓝 1) := by
    simpa using! (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have pos : 0 < logb 2 w := logb_pos (by norm_num) (by exact_mod_cast (show 1 < w by omega))
    rw [one_le_div pos, ← natCeil_logb_natCast, Nat.cast_ofNat]; exact Nat.le_ceil _
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have pos : 0 < logb 2 w := logb_pos (by norm_num) (by exact_mod_cast (show 1 < w by omega))
    rw [← natCeil_logb_natCast, Nat.cast_ofNat]
    simpa [add_div, pos.ne'] using div_le_div_of_nonneg_right (Nat.ceil_lt_add_one pos.le).le pos.le

/-- The lower-order term in Theorem 2 is `(4 + o(1)) n log₂(log₂ n) / log₂ n`,
where `n` ranges over the actual admissible encoding lengths. -/
theorem deficit_ratio : Tendsto (fun w : ℕ =>
    (12 * (clauses w : ℝ) * Nat.clog 2 w + 69 * clauses w) /
      ((length w : ℝ) * logb 2 (logb 2 (length w)) / logb 2 (length w))) atTop (𝓝 4) := by
  have top : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logs : Tendsto (fun w : ℕ => logb 2 w) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp top
  have inner : Tendsto (fun w : ℕ => logb 2 (logb 2 (length w)) / logb 2 w) atTop (𝓝 1) := by
    have a := (length_ratio.logb (b := 2) one_ne_zero).div_atTop logs
    have b := (tendsto_const_nhds (x := (1 : ℝ))).add a
    rw [add_zero] at b
    apply b.congr'
    filter_upwards [eventually_ge_atTop 2] with w hw
    have large : (1 : ℝ) < w := by exact_mod_cast (show 1 < w by omega)
    have pos := logb_pos (by norm_num : (1 : ℝ) < 2) large
    have big := (log_length_bounds hw).1
    rw [logb_div (by linarith : logb 2 (length w) ≠ 0) (by linarith : (w : ℝ) ≠ 0)]
    field_simp; ring
  have linear := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop top)
  rw [add_zero] at linear
  have num := (clog_ratio.const_mul 4).add ((tendsto_const_nhds (x := (23 : ℝ))).div_atTop logs)
  have ans := (num.mul length_ratio).div (linear.mul inner) (by norm_num)
  norm_num at ans
  apply ans.congr'
  filter_upwards [eventually_ge_atTop 2] with w hw
  have large : (1 : ℝ) < w := by exact_mod_cast (show 1 < w by omega)
  have pos := logb_pos (by norm_num : (1 : ℝ) < 2) large
  have big := large.trans_le (log_length_bounds hw).1
  have outer := logb_pos (by norm_num : (1 : ℝ) < 2) big
  have base : 0 < (clauses w : ℝ) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    exact_mod_cast (show 0 < clauses w by unfold clauses; omega)
  have eq : (length w : ℝ) = 3 * clauses w * (w+1 : ℝ) := by simp [length]
  dsimp
  rw [show (length w : ℝ) * logb 2 (logb 2 (length w)) =
    3 * clauses w * (w+1 : ℝ) * logb 2 (logb 2 (length w)) from congrArg (· * _) eq]
  have wp : (0 : ℝ) < w := by linarith
  have lp : 0 < logb 2 (length w) := by linarith
  field_simp
  ring

end
end ThreeSAT
