module

public import PachPolarTransfer

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection MeasureTheory Metric
variable {m : ℕ}

def ballSlice (m : ℕ) (t : ℝ) := slice (flat m) (closedBall 0 1) t

def upperSlice (m : ℕ) (t : ℝ) := if 0 < t then volume.real (ballSlice m t) else 0

lemma ballSlice_mem (x : V m) (t : ℝ) : x ∈ ballSlice m t ↔ t^2 + ‖x‖^2 ≤ 1 := by
  change plane (flat m) t x ∈ closedBall 0 1 ↔ _
  rw [mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg _) zero_le_one,
    plane_norm _ (axis_norm m),one_pow]

lemma ballSlice_small (m : ℕ) (t : ℝ) : ballSlice m t ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  nlinarith only [(ballSlice_mem x t).mp hx,sq_nonneg t,sq_nonneg (‖x‖-1)]

lemma ballSlice_finite (m : ℕ) (t : ℝ) : volume (ballSlice m t) ≠ ⊤ :=
  measure_ne_top_of_subset (ballSlice_small m t) (isCompact_closedBall _ _).measure_lt_top.ne

lemma ballSlice_even (m : ℕ) (t : ℝ) : ballSlice m (-t) = ballSlice m t := by
  ext x
  rw [ballSlice_mem,ballSlice_mem,neg_sq]

/-- The section at height zero is ignored only after integrating in
    height. Its transverse volume need not vanish. -/
theorem upper_integral (m : ℕ) : (∫ t, upperSlice m t) = ballKappa (m+1)/2 := by
  obtain ⟨hi,he⟩ := slice_formula (flat m) (axis_norm m) (isCompact_closedBall 0 1)
  have hu : Integrable (upperSlice m) := by
    have hu : upperSlice m = (Set.Ioi (0:ℝ)).indicator (fun t => volume.real (ballSlice m t)) := by
      funext t
      by_cases ht : 0 < t
      · rw [upperSlice,ite_eq_left ht,Set.indicator_of_mem (show t ∈ Set.Ioi (0:ℝ) from ht)]
      · rw [upperSlice,ite_eq_right ht,Set.indicator_of_notMem (show t ∉ Set.Ioi (0:ℝ) from ht)]
    rw [hu]
    exact hi.indicator measurableSet_Ioi
  have hn : Integrable (fun t => upperSlice m (-t)) := by simpa only [zero_sub] using hu.comp_sub_left 0
  have h : ballKappa (m+1) = ∫ t, upperSlice m t + upperSlice m (-t) := by
    refine he.trans (integral_congr_ae ?_)
    filter_upwards [volume.ae_ne (0:ℝ)] with t ht
    change volume.real (ballSlice m t) = _
    rcases ht.lt_or_gt with h|h
    · rw [upperSlice,upperSlice,ite_eq_right h.not_gt,ite_eq_left (neg_pos.mpr h),
        ballSlice_even,zero_add]
    · rw [upperSlice,upperSlice,ite_eq_left h,ite_eq_right (neg_neg_of_pos h).not_gt,add_zero]
  rw [integral_add hu hn,integral_neg_eq_self] at h
  linarith only [h]

end PachSelection.PolarComparison
