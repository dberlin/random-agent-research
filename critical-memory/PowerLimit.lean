module
public import Waves
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace CriticalMemory
noncomputable section
open Filter Real
open scoped Topology

/-- At diffusive widths the discrete multiplier converges to the heat multiplier.
Only eventual control of the widths is needed, even for the zero mode. -/
theorem power_limit (p : Source) (k : ℕ) (b : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (hb : Tendsto (fun n : ℕ => b n / √(n : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => (1 - decay p k / (b n)^2)^n) atTop (𝓝 (heat p c k)) := by
  by_cases hd : decay p k = 0
  · simp [hd, heat]
  let u := fun n : ℕ => -decay p k / (b n)^2
  have hn : Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 (-decay p k / c^2)) := by
    refine (tendsto_const_nhds (x := -decay p k) |>.div (hb.pow 2) (pow_ne_zero 2 hc.ne')).congr' ?_
    exact Eventually.of_forall fun n => by
      change -decay p k / (b n / √(n : ℝ))^2 = (n : ℝ) * (-decay p k / (b n)^2)
      rw [div_pow, sq_sqrt (Nat.cast_nonneg n), div_div_eq_mul_div,
        mul_comm (-decay p k), mul_div_assoc]
  have hu : Tendsto u atTop (𝓝 0) := by
    refine (hn.div_atTop tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn'
    exact mul_div_cancel_left₀ (u n) (by positivity : (n : ℝ) ≠ 0)
  have hu' : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
    filter_upwards [hn.eventually_ne (div_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero 2 hc.ne'))]
      with n h
    exact fun he => h (by rw [show u n = 0 from he, mul_zero])
  have hs : Tendsto (fun n => (u n)⁻¹ * log (1 + u n)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, log_one, sub_zero, smul_eq_mul, inv_one] using
      (hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto_slope_zero.comp hu'
  have h := hn.mul hs
  rw [mul_one] at h
  refine h.rexp.congr' ?_
  filter_upwards [hu'.eventually self_mem_nhdsWithin,
    hu.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)] with n hn' hpos
  have hne : u n ≠ 0 := hn'
  have hbase : 0 < 1 + u n := by linarith
  rw [← mul_assoc, mul_assoc (n : ℝ), mul_inv_cancel₀ hne, mul_one, exp_nat_mul, exp_log hbase]
  simp only [u, neg_div, sub_eq_add_neg]

end
end CriticalMemory
