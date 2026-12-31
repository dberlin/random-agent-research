module

public import PachPolarGrowth

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Real Metric MeasureTheory Filter
variable {m : ℕ} {L M : Change m}

lemma slice_increment {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (h : simplex (shape L) ⊆ simplex (shape M)) :
    sliceMass M t - sliceMass L t ≤ volume.real (simplex (shape M))-volume.real (simplex (shape L)) := by
  let B := closedBall (0 : V m) (radius t)
  have hx (A : Change m) : volume.real (B ∩ simplex (shape A)) +
      volume.real (simplex (shape A) \ B) = volume.real (simplex (shape A)) := by
    rw [Set.inter_comm]
    exact measureReal_inter_add_sdiff isClosed_closedBall.measurableSet (shape_compact A).measure_lt_top.ne
  have hmono := measureReal_mono (μ := volume) (Set.inter_subset_inter_right B h)
    ((measure_mono Set.inter_subset_right).trans_lt (shape_compact M).measure_lt_top).ne
  have hmono' := measureReal_mono (μ := volume)
    (show simplex (shape L) \ B ⊆ simplex (shape M) \ B from fun _ hx => ⟨h hx.1,hx.2⟩)
    ((measure_mono Set.sdiff_subset).trans_lt (shape_compact M).measure_lt_top).ne
  rw [sliceMass,sliceMass,ite_eq_left ht,ite_eq_left ht,← mul_sub]
  refine (mul_le_of_le_one_left (sub_nonneg.mpr hmono) (pow_le_one₀ ht.1.le ht.2.le)).trans ?_
  linarith only [hx M,hx L,hmono']

/-- Extend the regular dilation profile by zero at zero. -/
def scaledSlice (m : ℕ) (r : ℝ) := if h : 0 < r then sliceMass (scale m r h) else fun _ : ℝ => (0:ℝ)

def profile (m : ℕ) (r : ℝ) := (∫ t, scaledSlice m r t) / ballKappa (m+1)

lemma scaledSlice_pos (m : ℕ) {r : ℝ} (hr : 0 < r) :
    scaledSlice m r = sliceMass (scale m r hr) := by simp [scaledSlice,hr]

lemma scaledSlice_zero (m : ℕ) : scaledSlice m 0 = 0 := by
  funext t
  simp [scaledSlice]

lemma profile_zero (m : ℕ) : profile m 0 = 0 := by simp [profile,scaledSlice_zero]

lemma profile_eq {z : V (m+1)} {e : Frame z} {C : Cone m} {r : ℝ} {hr : 0 < r}
    (h : Chart C e (scale m r hr)) : angle C = profile m r := by
  rw [(angle_formula h).2,profile,scaledSlice_pos _ hr]

lemma slice_integrable (L : Change m) : Integrable (sliceMass L) := by
  obtain ⟨hp,hd⟩ := generated_sections (axis_norm m) (flat m) L
  exact (angle_formula (paired_charts (axis_norm m) hp hd).1).1

lemma scaled_integrable (m : ℕ) (r : ℝ) : Integrable (scaledSlice m r) := by
  by_cases h : 0 < r
  · rw [scaledSlice_pos m h]; exact slice_integrable _
  · simp [scaledSlice,h]

lemma scaled_slice_increment (hm : 0 < m) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) (t : ℝ) :
    scaledSlice m s t - scaledSlice m r t ≤ (Set.Ioo (0:ℝ) 1).indicator
      (fun _ => (s^m-r^m)*volume.real (model m)) t := by
  by_cases ht : t ∈ Set.Ioo (0:ℝ) 1
  · rw [Set.indicator_of_mem ht]
    rcases (hr.trans hs).eq_or_lt with hs'|hs'
    · have he : r = 0 := by linarith
      rw [← hs',he,sub_self,sub_self,zero_mul]
    rw [scaledSlice_pos m hs']
    rcases hr.eq_or_lt with hr'|hr'
    · rw [← hr',scaledSlice_zero,Pi.zero_apply,sub_zero,zero_pow hm.ne',sub_zero,← scale_volume hs',
        sliceMass,ite_eq_left ht]
      exact (mul_le_of_le_one_left measureReal_nonneg (pow_le_one₀ ht.1.le ht.2.le)).trans
        (measureReal_mono Set.inter_subset_right (shape_compact _).measure_lt_top.ne)
    rw [scaledSlice_pos m hr',sub_mul,← scale_volume hs',← scale_volume hr']
    exact slice_increment ht (scale_nested hr' hs' hs)
  · have h (r : ℝ) : scaledSlice m r t = 0 := by unfold scaledSlice; split <;> simp [sliceMass,ht]
    rw [h,h,sub_self,Set.indicator_of_notMem ht]

lemma profile_increment (hm : 0 < m) {r s : ℝ} (hr : 0 ≤ r) (hs : r ≤ s) :
    profile m s - profile m r ≤ (s^m-r^m)*volume.real (model m)/ballKappa (m+1) := by
  rw [profile,profile,← sub_div,← integral_sub (scaled_integrable m s) (scaled_integrable m r)]
  apply div_le_div_of_nonneg_right _ (ballKappa_pos (Nat.succ_pos _)).le
  have hi := (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (μ := (volume : Measure ℝ)) (s := Set.Ioo (0:ℝ) 1)
      (C := (s^m-r^m)*volume.real (model m)) (by simp))
  refine (integral_mono ((scaled_integrable m s).sub (scaled_integrable m r)) hi
    (scaled_slice_increment hm hr hs)).trans_eq ?_
  rw [integral_indicator measurableSet_Ioo,setIntegral_const]
  simp [Measure.real]

end PachSelection.PolarComparison
