module

public import Thm12_Bands

/-! # The power-law restriction range of the sharp wire price

For `1/2 < ε < 1`, the exponent giving `M^ε` free coordinates has `Θ(log b)`
scales and eventually satisfies the side conditions of both results. -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Real Filter
noncomputable section

/-- The scale window for `a ≥ M^ε`. The scale-count constants do not depend on `b`. -/
theorem power_range (lam Δ ε : ℝ) (hl : 0 < lam) (he : 1/2 < ε) (he' : ε < 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∃ A : ℝ,
      lam ≤ A ∧ A ≤ b / (2 * logb 2 b) ∧ (2 : ℝ)^b / (b : ℝ)^A = ((2 : ℝ)^b)^ε ∧
      4 * (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ (2 : ℝ)^b / (b : ℝ)^A ∧
      c * log b ≤ numScales lam A ∧ (numScales lam A : ℝ) ≤ C * log b := by
  have h5 := log_pos (by norm_num : (1 : ℝ) < 5/4)
  have h2 := log_pos one_lt_two
  have hε : 0 < 1 - ε := by linarith
  let K := 1 + (1 + |log lam|) / log (5/4)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(1/2) / log (5/4),by positivity,2*K,by positivity,eventually_atTop.mp ?_⟩
  have hs := eventually_atTop.mpr (ev_log_le_rpow (1/2) (lam / ((1-ε)*log 2)) (by norm_num))
  have ht := eventually_atTop.mpr (ev_rpow_le_two_pow 0 (4 * (sqrt 2 + Δ)) (ε-1/2) (by linarith))
  filter_upwards [hs,ht,eventually_ge_atTop 4] with b hsmall hbig hb
  have hb4 : 4 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith
  have hblog : 1 ≤ log b := by
    rw [← Real.exp_le_exp,Real.exp_log hb0]; linarith [Real.exp_one_lt_d9]
  have hb' : 0 < log b := by linarith
  let A := (1-ε) * b * log 2 / log b
  have hs1 : lam * (b : ℝ)^(1/2 : ℝ) ≤ A := by
    have h := (div_le_iff₀ (by positivity : 0 < (1-ε)*log 2)).mp
      (show lam * log b / ((1-ε)*log 2) ≤ (b : ℝ)^(1/2 : ℝ) by
        rw [mul_div_right_comm]; exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsmall)
    unfold A; rw [le_div_iff₀ hb']
    have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (b : ℝ)^(1/2 : ℝ))
    rw [← Real.sqrt_eq_rpow] at hh ⊢
    nlinarith only [hh,congrArg (fun z : ℝ => z * ((1-ε)*log 2)) (Real.sq_sqrt hb0.le)]
  have ha : lam ≤ A := (le_mul_of_one_le_right hl.le (Real.one_le_rpow (by linarith : 1 ≤ (b : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1/2))).trans hs1
  have hu : A ≤ b / (2 * logb 2 b) := by
    rw [logb,le_div_iff₀ (by positivity)]
    unfold A
    field_simp
    nlinarith
  have heq : (2 : ℝ)^b / (b : ℝ)^A = ((2 : ℝ)^b)^ε := by
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
    rw [log_div (by positivity) (by positivity),log_rpow hb0,log_rpow (by positivity),log_pow]
    unfold A; field_simp; ring
  refine ⟨A,ha,hu,heq,?_,?_,?_⟩
  · rw [heq, sqrt_eq_rpow ((2 : ℝ)^b), ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two]
    rw [Real.rpow_zero,mul_one] at hbig
    refine (mul_le_mul_of_nonneg_right hbig (by positivity)).trans ?_
    rw [← Real.rpow_add two_pos, show (ε-1/2) * b + b * (1/2) = b * ε by ring]
  · have h := hs1.trans (scale_index hl ha).2
    have h' := le_of_mul_le_mul_left h hl
    have ht' := log_le_log (by positivity) h'
    rw [log_rpow hb0,log_pow] at ht'
    rw [div_mul_eq_mul_div,div_le_iff₀ h5]
    exact ht'
  · exact (log_scale_count hl ha (by linarith) hu).trans
      (by change K * (1 + log b) ≤ _; nlinarith)

end
end SelectiveLookup.Thm12
