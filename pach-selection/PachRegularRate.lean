module

public import PachRegularSandwich

@[expose] public section
noncomputable section
namespace PachSelection
open Real Filter Topology

/-- The radial expectation changes the logarithm by at most one, uniformly
in the dimension. -/
lemma regularSolidAngle_log_envelope {k : ℕ} (hk : 0 < k) :
    |log (regularSolidAngle k) + log ((k.factorial:ℝ)*ballKappa k) - log ((k:ℝ)+1)/2| ≤ 1 := by
  have hb := ballKappa_pos hk
  have hx : (0:ℝ) < k := by exact_mod_cast hk
  have hp := regularSolidAngle_pos hk
  obtain ⟨hl,hu⟩ := regular_angle_bounds hk
  have h₁ := Real.log_le_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_div (by positivity) (by positivity),log_sqrt (by positivity)] at h₁
  have h₂ := log_le_sub_one_of_pos (show 0 < 1+2/((k:ℝ)+1) by positivity)
  have h₃ : (k:ℝ) * (2/((k:ℝ)+1)) ≤ 2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  unfold vertexUpper at hu
  have h₄ := Real.log_le_log hp (hu.trans (mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity))))
  rw [log_div (by positivity) (by positivity),log_sqrt (by positivity)] at h₄
  rw [abs_le]
  exact ⟨by linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ hx.le],by linarith only [h₄]⟩

/-- Quantitative logarithmic remainder for the regular vertex angle itself,
using actual Euclidean ball volumes. -/
theorem regularSolidAngle_log_rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k →
    |log (regularSolidAngle k) - (k:ℝ)/2 * log (exp 1 / (2*π*k))| ≤ C + 1.5*log k := by
  obtain ⟨C,hC,h⟩ := factorial_ball_log_bound
  refine ⟨C+2,by positivity,fun k hk => ?_⟩
  have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have h₁ := abs_le.mp (h k hk)
  have h₂ := abs_le.mp (regularSolidAngle_log_envelope hk)
  have h₃ := Real.log_le_log (by positivity : 0 < (k:ℝ)+1) (show (k:ℝ)+1 ≤ 2*k by linarith)
  rw [log_mul (by norm_num) hp.ne'] at h₃
  have h₄ := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  have h₅ := log_nonneg (show (1:ℝ) ≤ k+1 by linarith)
  rw [log_div (by positivity) (by positivity),log_exp,log_mul (by positivity) hp.ne',abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃,h₄,h₅,log_nonneg hx]

/-- The regular angle has the same sharp exponential base as the finite
selection constant, independently of any assumptions in Theorem 10. -/
theorem regularSolidAngle_limit :
    Tendsto (fun k : ℕ => √(k:ℝ) * regularSolidAngle k ^ (1/(k:ℝ))) atTop
      (𝓝 (√(exp 1/(2*π)))) := by
  obtain ⟨C,hC,h⟩ := regularSolidAngle_log_rate
  refine normalized_root_limit (ν := 1/2) (C := C+1.5) (by norm_num) ?_ ?_
  · exact (eventually_gt_atTop 0).mono (fun _ hk => regularSolidAngle_pos hk)
  · have hz := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1-1/2 by norm_num)).def
      (show (0:ℝ) < 1 by norm_num)
    filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually hz] with k hk hlog
    have hx : (1:ℝ) ≤ k := by exact_mod_cast hk
    simp only [Real.norm_eq_abs,one_mul,abs_of_nonneg (log_nonneg hx),
      abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx) _)] at hlog
    have hc := mul_le_mul_of_nonneg_left (one_le_rpow hx (show (0:ℝ) ≤ 1-1/2 by norm_num)) hC
    exact (h k hk).trans (by linarith only [hlog,hc])

end PachSelection
