module

public import TiltIntervalDefs
public import TiltRadiusBounds

@[expose] public section
namespace GaussianOrthoplex

noncomputable def intervalCost (t l x : ℝ) : ℝ :=
  (x * (x + t) - 2 * tiltMean t 0 (fun y => y ^ 2)) * intervalWeight t l x

theorem continuous_intervalCost (t l : ℝ) : Continuous (intervalCost t l) := by
  unfold intervalCost intervalWeight tiltWeight
  fun_prop

theorem intervalCost_lower {t : ℝ} (ht : 0 < t) (l x : ℝ) :
    -(t ^ 2) * intervalWeight t l x ≤ intervalCost t l x := by
  apply mul_le_mul_of_nonneg_right _ (intervalWeight_pos t l x).le
  linarith only [sq_nonneg (2 * x + t), (tiltMean_zero_sq_bounds ht).2, sq_nonneg t]

theorem intervalCost_upper_half {t x : ℝ} (ht : 0 < t) (hx : t / 2 ≤ x) (l : ℝ) :
    t ^ 2 / 12 * intervalWeight t l x ≤ intervalCost t l x := by
  apply mul_le_mul_of_nonneg_right _ (intervalWeight_pos t l x).le
  have hm := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x + 3 * t / 2 by linarith)
  linarith only [hm, (tiltMean_zero_sq_bounds ht).2]

theorem interval_cost_negative {t b l : ℝ} (ht : 0 < t) (hb : b < t)
    (hi : intervalObjective t b l ≤ 0) : (∫ x in b..t, intervalCost t l x) < 0 := by
  have hp := mul_pos (tiltMean_zero_sq_pos ht) (sq_pos_of_pos (intervalA_pos ht hb l))
  have hn : (∫ x in b..t, intervalCost t l x) / tiltIntegral t 0 (fun _ => 1) < 0 := by
    unfold intervalObjective at hi
    unfold intervalCost
    linarith only [hi, hp]
  have h := (div_lt_iff₀ (tiltIntegral_one_pos 0 ht)).mp hn
  rwa [zero_mul] at h

theorem upper_endpoint_positive {t : ℝ} (ht : 0 < t) (l : ℝ) :
    0 < intervalObjective t (t / 2) l := by
  by_contra! hi
  have hn := interval_cost_negative ht (by linarith) hi
  refine hn.not_ge (intervalIntegral.integral_nonneg (by linarith) ?_)
  intro x hx
  exact (mul_nonneg (by positivity) (intervalWeight_pos t l x).le).trans
    (intervalCost_upper_half ht hx.1 l)

theorem nonpositive_interval_mass_bound {t b l : ℝ} (ht : 0 < t) (hb : b < t)
    (hi : intervalObjective t b l ≤ 0) :
    tiltMean t 0 (fun y => y ^ 2) * (∫ x in b..t, intervalWeight t l x) ≤
      t ^ 2 * tiltIntegral t 0 (fun _ => 1) := by
  have hc : Continuous (fun x => -(t ^ 2) * intervalWeight t l x) := by
    unfold intervalWeight tiltWeight
    fun_prop
  have hlow := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hb.le (hc.intervalIntegrable _ _)
    ((continuous_intervalCost t l).intervalIntegrable _ _) (fun x _ => intervalCost_lower ht l x)
  rw [intervalIntegral.integral_const_mul] at hlow
  have hq := tiltIntegral_one_pos 0 ht
  have hdiv := div_le_div_of_nonneg_right hlow hq.le
  rw [mul_div_assoc] at hdiv
  change -(t ^ 2) * intervalA t b l ≤ _ at hdiv
  unfold intervalCost at hdiv
  unfold intervalObjective at hi
  have ha : tiltMean t 0 (fun y => y ^ 2) * intervalA t b l ≤ t ^ 2 := by
    apply (mul_le_mul_iff_left₀ (intervalA_pos ht hb l)).mp
    linarith only [hi, hdiv]
  unfold intervalA at ha
  rw [← mul_div_assoc] at ha
  exact (div_le_iff₀ hq).mp ha

end GaussianOrthoplex
