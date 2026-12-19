module
public import EntropyRate

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Filter
open scoped Topology ENNReal

private lemma log_length_ratio : Tendsto (fun n : ℕ => logLength n / log n) atTop (𝓝 1) := by
  have ht := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (Real.log 2)).const_add 1
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    rw [one_le_div (log_pos hn')]
    exact log_le_log (by linarith) (by linarith : (n:ℝ) ≤ n+1)
  · filter_upwards [eventually_gt_atTop 1] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have he := log_le_log (by positivity) (by linarith : (n:ℝ)+1 ≤ 2*n)
    rw [log_mul (by norm_num) (by linarith)] at he
    change logLength n / log n ≤ 1 + log 2 / log n
    rw [div_le_iff₀ (log_pos hn'),add_mul,div_mul_cancel₀ _ (log_pos hn').ne',one_mul,add_comm]
    exact he

namespace CriticalSource
variable (s : CriticalSource)

/-- Theorem 3 (common survival coefficient). The mask variance fraction
and the standard deviation are computed from the source. The rate uses actual
increment-law relative entropy and is strictly below one half, so the overlap
limit is an asymptotic equivalent with nonzero leading term. -/
theorem theorem_three (ha : 1/2 < s.a) :
    (∀ u, 0 < u → windowKL s.rho u ≠ ∞) ∧
    Tendsto (fun u => (windowKL s.rho u).toReal / u) atTop (𝓝 (1/2-gamma s.rho)) ∧
    0 < gamma s.rho ∧
    Tendsto (fun n : ℕ => (peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n)) /
      log n) atTop (𝓝 (gamma s.rho)) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) / log n * bestOverlap (s.law n) (s.mask n))
      atTop (𝓝 (√(2 / π) / s.walk.sigma * gamma s.rho)) := by
  obtain ⟨hfin,hkl,hr,hpos⟩ := entropy_rate (s.rho_mem ha) s.walk.sigma_pos
  obtain ⟨hD,hO⟩ := s.optima_of_survivor_entropy ha hr
  rw [sub_sub_cancel] at hD hO
  refine ⟨hfin,hkl,hpos,?_,?_⟩
  · have ht := hD.mul log_length_ratio
    rw [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [logLength_tendsto.eventually_gt_atTop 0] with n hn
    rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']
  · have ht := hO.mul log_length_ratio
    rw [mul_one] at ht
    refine ht.congr' ?_
    filter_upwards [logLength_tendsto.eventually_gt_atTop 0] with n hn
    rw [mul_right_comm,← mul_div_assoc,div_mul_cancel₀ _ hn.ne']

end CriticalSource
end
end CriticalOverlap
