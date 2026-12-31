module

public import PachBorelRate

@[expose] public section
noncomputable section
namespace PachSelection.VolumeRatio
open Real Filter Topology

private lemma decay {C ν : ℝ} (hν : 0 < ν) (A : ℝ) {err : ℕ → ℝ}
    (bound : ∀ᶠ k : ℕ in atTop, |err k| ≤ C * (k:ℝ) ^ (1-ν)) :
    Tendsto (fun k : ℕ => |err k| / ((k:ℝ) / log (k:ℝ) ^ A)) atTop (𝓝 0) := by
  have little : Tendsto (fun k : ℕ => C * (log (k:ℝ)^A / (k:ℝ)^ν)) atTop (𝓝 0) := by
    have h := ((isLittleO_log_rpow_rpow_atTop A hν).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa only [Function.comp_def,mul_zero] using h
  have pos : ∀ᶠ k : ℕ in atTop, 1 < (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds little
  · filter_upwards [pos] with k hk
    have h := log_pos hk
    positivity
  filter_upwards [bound,pos] with k h hk
  have hlog := log_pos hk
  have hp : 0 < (k:ℝ) := zero_lt_one.trans hk
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ)/log (k:ℝ)^A)).trans_eq ?_
  rw [rpow_sub hp,rpow_one,div_div_eq_mul_div]
  field_simp

/-- Sharp form of Theorem 2: the remainder in the logarithmic asymptotic
    is little-o even after charging an arbitrary fixed power of log k.
    These are the finite and Borel extrema, not a chosen sequence of lists. -/
theorem logarithmic_error (A : ℝ) :
    let scale := fun k : ℕ => (k:ℝ) / log (k:ℝ) ^ A
    let leading := fun k : ℕ => (k:ℝ)/2 * log (exp 1 / (2*π*k))
    Tendsto (fun k => |log (selectionConstant k) - leading k| / scale k) atTop (𝓝 0) ∧
    Tendsto (fun k => |log (measureSelectionConstant k) - leading k| / scale k) atTop (𝓝 0) := by
  intro scale leading
  obtain ⟨C,h⟩ := selectionConstant_log_rate
  obtain ⟨D,j⟩ := measureSelectionConstant_log_rate
  have pos : (0:ℝ) < 1/16000000000 := by norm_num
  exact ⟨decay (C:=C) (err:=fun k => log (selectionConstant k) - leading k) pos A h,
    decay (C:=D) (err:=fun k => log (measureSelectionConstant k) - leading k) pos A j⟩

end PachSelection.VolumeRatio
