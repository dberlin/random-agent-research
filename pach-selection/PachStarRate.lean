module

public import PachFactorialRate
public import PachFloorSelectFiber

@[expose] public section
noncomputable section
namespace PachSelection
open Real Filter Topology

/-- Convert a limit in normalized logarithms to the corresponding positive
exponential base, allowing arbitrary real values before eventual positivity. -/
lemma normalized_log_to_root {f : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ∀ᶠ k in atTop, 0 < f k)
    (h : Tendsto (fun k : ℕ => log k/2 + log (f k)/k) atTop (𝓝 (log b))) :
    Tendsto (fun k : ℕ => √(k:ℝ)*f k^(1/(k:ℝ))) atTop (𝓝 b) := by
  have he := h.rexp
  rw [exp_log hb] at he
  apply he.congr'
  filter_upwards [hf,eventually_gt_atTop 0] with k hfk hk
  rw [exp_add,exp_half,exp_log (by positivity),rpow_def_of_pos hfk,← mul_one_div (log (f k))]

theorem determinantFloor_limit :
    Tendsto (fun k : ℕ => determinantFloor (k+1) ^ (1/(k:ℝ))) atTop (𝓝 (1/exp 1)) := by
  have h := determinantFloor_log_limit.rexp
  rw [exp_neg,← one_div] at h
  apply h.congr'
  filter_upwards with k
  rw [rpow_def_of_pos (determinantFloor_pos (Nat.succ_pos _)),mul_one_div]

/-- The sharp lower bound uses the ball volume one dimension above the
factorial. -/
theorem factorial_ball_shifted_limit :
    Tendsto (fun k : ℕ => √(k:ℝ) * (1 / ((k.factorial:ℝ)*ballKappa (k+1))) ^ (1/(k:ℝ)))
      atTop (𝓝 (√(exp 1/(2*π)))) := by
  apply normalized_log_to_root (by positivity)
  · filter_upwards with k
    have h := ballKappa_pos (Nat.succ_pos k)
    positivity
  rw [log_sqrt (by positivity),log_div (by positivity) (by positivity),log_exp]
  simpa only [one_div,log_inv,neg_div,← sub_eq_add_neg] using shifted_baseLog_limit

lemma determinantFloor_succ (k : ℕ) : determinantFloor (k+1) = (k.factorial:ℝ)/((k:ℝ)+1)^k := by
  rw [determinantFloor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  field_simp

lemma alphaStar_log {k : ℕ} (hk : 0 < k) :
    log k/2 + log (alphaStar k)/k = baseLog k + 2*(log (determinantFloor (k+1))/k) -
      log 2 - (1/96 + log 2)/(k:ℝ) - log ((k:ℝ)+1)/k := by
  have hb := ballKappa_pos hk
  have hg := pow_ne_zero 2 (determinantFloor_pos (Nat.succ_pos k)).ne'
  have hx : (0:ℝ) < k := by positivity
  have he : alphaStar k = exp (-1/96)*determinantFloor (k+1)^2 /
      (((k.factorial:ℝ)*ballKappa k)*(2*((k:ℝ)+1))*2^k) := by
    rw [alphaStar,determinantFloor_succ,mul_pow]
    field_simp
  rw [he,log_div (by positivity) (by positivity),log_mul (by positivity) hg,
    log_exp,log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity),log_pow,Nat.cast_ofNat,baseLog]
  field_simp
  ring

/-- The all-dimensional cube construction has exponential base
`1/(2e√(2πe))`, before the translated-cell improvement. -/
theorem alphaStar_limit :
    Tendsto (fun k : ℕ => √(k:ℝ)*alphaStar k ^ (1/(k:ℝ))) atTop
      (𝓝 (1/(2*exp 1*√(2*π*exp 1)))) := by
  apply normalized_log_to_root (by positivity) ((eventually_gt_atTop 0).mono (fun _ hk => alphaStar_pos hk))
  have h₀ := (tendsto_const_nhds (x := 1/96+log 2)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (((baseLog_limit.add (determinantFloor_log_limit.const_mul 2)).sub_const
    (log 2)).sub h₀).sub log_succ_div
  rw [log_div (by norm_num) (by positivity),log_one,log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_sqrt (by positivity),log_mul (by positivity) (by positivity),
    log_exp]
  rw [show 0 - (log 2 + 1 + (log (2*π)+1)/2) =
    (1-log (2*π))/2 + 2*(-1) - log 2 - 0 - 0 by ring]
  exact h.congr' ((eventually_gt_atTop 0).mono (fun _ hk => (alphaStar_log hk).symm))

end PachSelection
