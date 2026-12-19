module
public import CriticalOverlap
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real Filter
open scoped Topology Classical

variable {n : ℕ} (p : Source n) (μ : Mask n → ℝ)

theorem entropy_attained :
    ∃ f : Bits n → Bits n, Transmits f ∧ ∀ g, Transmits g →
      average μ (fun m => divergence p m f) ≤ average μ (fun m => divergence p m g) := by
  let s := (univ : Finset (Bits n → Bits n)).filter Transmits
  obtain ⟨f,hf,_⟩ := attained p μ
  have h : s.Nonempty := ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨g,hg,he⟩ := exists_min_image s (fun g => average μ (fun m => divergence p m g)) h
  exact ⟨g,(mem_filter.mp hg).2,fun u hu => he u (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

def bestKL := average μ (fun m => divergence p m (entropy_attained p μ).choose)
def peakMean := average μ (fun m => expect p (peak p m))
def correctedPeak := average μ (fun m => expect p (fun x =>
  peak p m x + log (survival p m (tau p m x))))

private lemma correct (m : Mask n) :
    expect p (peak p m) - logLength n ≤
      expect p (fun x => peak p m x + log (survival p m (tau p m x))) := by
  have hr : expect p (fun x => log (prob p (Record p m (tau p m x)))) ≤ 0 := by
    refine sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (mass_pos p x).le ?_
    have h := realized_pos p (tau p m) x
    rw [time_factorization] at h
    exact log_nonpos ((mul_pos_iff_of_pos_right (survival_pos p m x)).mp h).le (prob_le_one p _)
  rw [survival_entropy_identity]
  unfold logLength; linarith only [hr,timeEntropy_le_log p m]

/-- All three comparisons for the minimum over mask-independent causal flips. -/
theorem entropy_optimum (hμ : ∀ m, 0 ≤ μ m) (hn : ∑ m, μ m = 1) :
    peakMean p μ - logLength n ≤ correctedPeak p μ ∧ correctedPeak p μ ≤ bestKL p μ ∧
      bestKL p μ ≤ peakMean p μ + logLength n := by
  obtain ⟨hl,f,hf,hu⟩ := entropy_sandwich p μ hμ
  refine ⟨?_,hl _ (entropy_attained p μ).choose_spec.1.causal,?_⟩
  · have he : peakMean p μ - logLength n = average μ (fun m =>
        expect p (peak p m) - logLength n) := by
      simp only [peakMean,average,mul_sub,sum_sub_distrib,← sum_mul,hn,one_mul]
    rw [he]; unfold average correctedPeak
    refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (correct p m) (hμ m)
  · apply ((entropy_attained p μ).choose_spec.2 f hf).trans
    apply hu.trans_eq
    simp only [peakMean,logLength,average,mul_add,sum_add_distrib,← sum_mul,hn,one_mul]

theorem logLength_div_sqrt : Tendsto (fun n : ℕ => logLength n / √(n:ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hs).const_mul 2
  have hb := ((hs.const_div_atTop (log 2)).add ht)
  rw [mul_zero,add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · exact Eventually.of_forall fun n => div_nonneg (logLength_nonneg n) (sqrt_nonneg _)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 := log_le_log (show 0 < (n:ℝ)+1 by positivity) (show (n:ℝ)+1 ≤ 2*n by linarith)
  rw [log_mul (by norm_num) (by linarith)] at h2
  change logLength n / √(n:ℝ) ≤ log 2 / √(n:ℝ) + 2 * (log (√(n:ℝ)) / √(n:ℝ))
  rw [← mul_div_assoc,← add_div,log_sqrt (by positivity)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _); unfold logLength; linarith

/-- On the square-root scale the optimal entropy and expected maximum have
identical limits, even for changing source and mask laws. -/
theorem entropy_diffusion (P : ∀ n, Source n) (M : ∀ n, Mask n → ℝ)
    (hp : ∀ n m, 0 ≤ M n m) (hm : ∀ n, ∑ m, M n m = 1) {c : ℝ}
    (hc : Tendsto (fun n : ℕ => peakMean (P n) (M n) / √(n:ℝ)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => bestKL (P n) (M n) / √(n:ℝ)) atTop (𝓝 c) := by
  have hl := logLength_div_sqrt
  have hlow := hc.sub hl
  have hhigh := hc.add hl
  rw [sub_zero] at hlow; rw [add_zero] at hhigh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
  · filter_upwards with n
    obtain ⟨h1,h2,_⟩ := entropy_optimum (P n) (M n) (hp n) (hm n)
    rw [← sub_div]; exact div_le_div_of_nonneg_right (h1.trans h2) (sqrt_nonneg _)
  · filter_upwards with n
    rw [← add_div]
    exact div_le_div_of_nonneg_right (entropy_optimum (P n) (M n) (hp n) (hm n)).2.2 (sqrt_nonneg _)

end
end CriticalOverlap
