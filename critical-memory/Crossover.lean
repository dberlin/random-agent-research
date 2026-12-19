module
public import SpectralRate
public import CosStep
public import Evolution
public import PowerLimit
public import Spectrum

@[expose] public section
namespace CriticalMemory
noncomputable section
open Filter Real
open scoped Topology

variable (p : Source) (hp : critical p)
include hp

lemma mode_tendsto (k : ℕ) {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : Tendsto (fun n : ℕ => b n / √(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => mode p k (b n) n) atTop (𝓝 (heat p c k)) := by
  obtain ⟨A,_,he⟩ := mode_error p k (cosine_step p ((centered_iff p).mpr hp) k)
  have hg := capacity_growth hc hb
  have hpow := power_limit p k b hc hb
  have hdiff : Tendsto (fun n => mode p k (b n) n - (1 - decay p k / (b n)^2)^n)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (error_vanishes hc hb p hp A) (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hg.eventually_ge_atTop 1, hg.eventually_ge_atTop (decay p k)] with n hn hk
    exact he _ hn (by nlinarith) n
  simpa only [sub_add_cancel,zero_add] using hdiff.add hpow

lemma gain_limit {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : Tendsto (fun n : ℕ => b n / √(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => expect p n (gain p (b n) 0) / √(n:ℝ)) atTop (𝓝 (curve p c)) := by
  exact gain_from_potential hc hb p hp (spectral_limit p b
    ((capacity_growth hc hb).eventually_gt_atTop 0) (fun k => mode_tendsto p hp k hc hb))

/-- Diffusive memory schedules: the exact interpolation for every positive
finite limit of log-width divided by square root of the block length. -/
theorem crossover (w : ℕ → ℕ) (s : ∀ n, Fin (w n)) {c : ℝ} (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => log (w n) / √(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n => best p n (s n) / √(n:ℝ)) atTop (𝓝 (curve p c)) := by
  let u := fun n : ℕ => 2 * log (√(n:ℝ))
  let plus := fun n : ℕ => log (w n) + 2*u n
  let minus := fun n : ℕ => log (w n) - 2*u n
  have hu : Tendsto (fun n : ℕ => u n / √(n:ℝ)) atTop (𝓝 0) := by
    have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp root_growth
    simpa [u, Function.comp_def,mul_div_assoc] using hl.const_mul 2
  have h₁ : Tendsto (fun n : ℕ => plus n / √(n:ℝ)) atTop (𝓝 c) := by
    simpa only [plus,add_div,mul_div_assoc,mul_zero,add_zero] using hw.add (hu.const_mul 2)
  have h₂ : Tendsto (fun n : ℕ => minus n / √(n:ℝ)) atTop (𝓝 c) := by
    simpa only [minus,sub_div,mul_div_assoc,mul_zero,sub_zero] using hw.sub (hu.const_mul 2)
  have haux : ∀ᶠ n : ℕ in atTop, 0 ≤ u n ∧ 2 * u n ≤ log (w n) ∧ (n:ℝ) * exp (-u n) = 1 := by
    filter_upwards [root_growth.eventually_ge_atTop 1,
      (capacity_growth hc h₂).eventually_ge_atTop 0] with n hn hm
    have hs : 0 < √(n:ℝ) := by linarith
    refine ⟨mul_nonneg (by norm_num) (log_nonneg hn), sub_nonneg.mp hm, ?_⟩
    unfold u; rw [exp_neg,two_mul,exp_add,exp_log hs,← sq,Real.sq_sqrt (by positivity)]
    exact mul_inv_cancel₀ (show (n:ℝ) ≠ 0 from (Real.sqrt_pos.mp hs).ne')
  have low := (gain_limit p hp hc h₁).sub (hu.add (root_growth.const_div_atTop 2))
  have high := (gain_limit p hp hc h₂).add (hu.add (root_growth.const_div_atTop 1))
  rw [add_zero,sub_zero] at low
  rw [add_zero,add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [haux] with n hn
    obtain ⟨hn, hw', he⟩ := hn
    have h := (comparison p n (s n) hn hw').1
    rw [mul_assoc,he,mul_one] at h
    simp only [← add_div, ← sub_div,plus]
    exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)
  · filter_upwards [haux] with n hn
    obtain ⟨hn, hw', he⟩ := hn
    have h := (comparison p n (s n) hn hw').2
    rw [he,add_assoc] at h
    simp only [← add_div,minus]
    exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

end
end CriticalMemory
