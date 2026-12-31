module

public import PachPlusDraw

@[expose] public section
noncomputable section
namespace PachSelection
open Real Filter Topology PlusCell PlusPerm

lemma succ_cast_top : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop := by
  simpa only [Nat.cast_add,Nat.cast_one,Function.comp_def] using
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)

lemma succ_log_pow (p : ℕ) :
    Tendsto (fun k : ℕ => log ((k:ℝ)+1)^p / k) atTop (𝓝 0) := by
  simpa [Function.comp_def] using
    (tendsto_pow_log_div_mul_add_atTop 1 (-1) p one_ne_zero).comp succ_cast_top

lemma succ_log_sqrt (p : ℕ) :
    Tendsto (fun k : ℕ => log ((k:ℝ)+1)^p * √(log ((k:ℝ)+1)/((k:ℝ)+1))) atTop (𝓝 0) := by
  have h := ((tendsto_pow_log_div_mul_add_atTop 1 0 (p*2+1) one_ne_zero).comp succ_cast_top).sqrt
  rw [sqrt_zero] at h
  apply h.congr'
  filter_upwards with k
  have hn : 0 ≤ log ((k:ℝ)+1) := log_nonneg (by simp)
  simp only [Function.comp_apply,one_mul,add_zero]
  rw [pow_succ _ (p*2),pow_mul,mul_div_assoc,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]

/-- The scale loss in Theorem 2′ tends to zero, including the cutoff factor
multiplying the trimming tolerance. -/
theorem plus_scale_limit : Tendsto PlusCell.scale atTop (𝓝 1) := by
  have h₁ := (succ_log_pow 1).const_mul 4
  have h₂ := (succ_log_pow 2).const_mul 16
  have h₃ := (succ_log_sqrt 2).const_mul 128
  have h₄ := (succ_log_sqrt 3).const_mul 512
  have h : Tendsto (fun k => (1+cutoff k)*tau k) atTop (𝓝 0) := by
    have he := ((h₁.add h₂).add h₃).add h₄
    simp only [mul_zero,add_zero] at he
    apply he.congr'
    filter_upwards with k
    unfold tau cutoff
    ring
  have bound := (tendsto_const_nhds (x := (1:ℝ))).div ((h.const_mul 4).const_add 1) (by norm_num)
  simp only [mul_zero,add_zero,div_one] at bound
  apply bound.congr'
  filter_upwards with k
  simp only [Pi.div_apply,PlusCell.scale,mul_assoc]

/-- The displacement correction in the retained mass is subexponential. -/
theorem plus_eta_limit : Tendsto PlusPerm.eta atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => log ((k:ℝ)+1)/√((k:ℝ)+1)) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp succ_cast_top).sqrt
    rw [sqrt_zero] at ht
    apply ht.congr'
    filter_upwards with k
    simp only [Function.comp_apply,one_mul,add_zero]
    rw [sqrt_div (sq_nonneg _),sqrt_sq (log_nonneg (by simp))]
  have he := plus_scale_limit.mul ((h.const_mul 12).add ((succ_log_sqrt 1).const_mul 32))
  simp only [mul_zero,add_zero] at he
  apply he.congr'
  filter_upwards with k
  unfold PlusPerm.eta cutoff
  rw [sqrt_div (log_nonneg (by simp))]
  ring

end PachSelection
