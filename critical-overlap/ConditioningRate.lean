module
public import PathSampling

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

/-- The logarithm of the slowly varying barrier contributes no logarithmic
rate. The normalization is valid for every positive limiting prefactor. -/
lemma conditioning_rate (q : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 * q n) atTop (𝓝 c)) :
    Tendsto (fun n => -log (q n) / logLength n) atTop (𝓝 (1/2)) := by
  have hl := logLength_tendsto
  have h₁ := ((h.log hc.ne').div_atTop hl)
  have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl).const_mul 2
  have hr : Tendsto (fun n : ℕ => log (√(n:ℝ))/logLength n) atTop (𝓝 (1/2)) := by
    have ht := hl.const_div_atTop (log 2)
    have ht' := ht.const_sub (1/2)
    rw [sub_zero] at ht'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht' tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0,hl.eventually_gt_atTop 0] with n hn hl'
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hsq : √((n:ℝ)+1) ≤ 2 * √(n:ℝ) := by
        rw [sqrt_le_left (by positivity),mul_pow,sq_sqrt (by positivity)]
        linarith only [hn']
      have he := log_le_log (by positivity) hsq
      rw [log_sqrt (by positivity),log_mul (by norm_num) (by positivity)] at he
      rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hl']
      unfold logLength
      linarith only [he]
    filter_upwards [eventually_gt_atTop 0,hl.eventually_gt_atTop 0] with n hn hl'
    rw [log_sqrt (by positivity),div_le_iff₀ hl']
    unfold logLength
    linarith only [log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ n+1)]
  have ht := (hr.sub h₂).sub h₁
  rw [mul_zero,sub_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0,hl.eventually_gt_atTop 0,h.eventually_const_lt hc] with n hn hln hp
  have hq := pos_of_mul_pos_right hp (by positivity)
  simp only [Function.comp_apply,id_eq]
  rw [log_mul (by positivity) hq.ne',log_div (by positivity) (by positivity),log_pow]
  push_cast
  ring

end
end CriticalOverlap
