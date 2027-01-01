module

public import TiltObjectiveBounds

@[expose] public section
namespace GaussianOrthoplex
open Real Set Filter

/-- A lower bound for the tilted mass from any interior subinterval. -/
private theorem intervalA_subinterval {t b u v l L : ℝ} (hbu : b ≤ u) (huv : u ≤ v) (hvt : v ≤ t)
    (hl : ∀ x ∈ Icc u v, L ≤ intervalWeight t l x) :
    (v - u) * L ≤ ∫ x in b..t, intervalWeight t l x := by
  have hc := continuous_intervalWeight t l
  have he := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) huv
    ((show Continuous (fun _ : ℝ => L) from continuous_const).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) hl
  rw [intervalIntegral.integral_const, smul_eq_mul] at he
  exact he.trans (intervalIntegral.integral_mono_interval hbu huv hvt
    (Eventually.of_forall (fun x => (intervalWeight_pos t l x).le)) (hc.intervalIntegrable _ _))

private theorem lower_tiltWeight_zero {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) :
    tiltWeight 0 t ≤ tiltWeight 0 x := by
  unfold tiltWeight
  apply exp_le_exp.mpr
  rw [zero_mul, zero_mul]
  linarith only [pow_le_pow_left₀ hx hxt 2]

/-- For nonpositive tilt use the second-to-last quarter. -/
theorem interval_mass_lower_left {t b l : ℝ} (ht : 0 < t) (hb : b ≤ t / 2) (hl : l ≤ 0) :
    t / 4 * (tiltWeight 0 t * exp (-l * t / 4)) ≤ ∫ x in b..t, intervalWeight t l x := by
  have ha : t / 2 ≤ 3 * t / 4 := by linarith
  have hc : 3 * t / 4 ≤ t := by linarith
  rw [show t / 4 = 3 * t / 4 - t / 2 by ring]
  apply intervalA_subinterval hb ha hc
  intro x hx
  apply mul_le_mul (lower_tiltWeight_zero (by linarith [hx.1]) (hx.2.trans hc)) _
    (exp_pos _).le (tiltWeight_pos 0 x).le
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonpos_left hx.2 hl]

/-- For nonnegative tilt use the last quarter. -/
theorem interval_mass_lower_right {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l) :
    t / 4 * (tiltWeight 0 t * exp (-l * t / 4)) ≤ ∫ x in (t / 2)..t, intervalWeight t l x := by
  have ha : t / 2 ≤ 3 * t / 4 := by linarith
  have hc : 3 * t / 4 ≤ t := by linarith
  rw [show t / 4 = t - 3 * t / 4 by ring]
  apply intervalA_subinterval ha hc le_rfl
  intro x hx
  apply mul_le_mul (lower_tiltWeight_zero (by linarith [hx.1]) hx.2) _
    (exp_pos _).le (tiltWeight_pos 0 x).le
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hx.1 hl]

/-- The lower half has exponentially smaller density than the last quarter. -/
theorem interval_mass_upper_left {t b l : ℝ} (_ht : 0 < t) (hb : -2 * t ≤ b)
    (hb' : b ≤ t / 2) (hl : 0 ≤ l) :
    (∫ x in b..(t / 2), intervalWeight t l x) ≤ (5 * t / 2) * exp (-l * t / 2) := by
  have hc := continuous_intervalWeight t l
  have he : ∀ x ∈ Icc b (t / 2), intervalWeight t l x ≤ exp (-l * t / 2) := by
    intro x hx
    unfold intervalWeight tiltWeight
    rw [← exp_add, zero_mul]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hx.2 hl, sq_nonneg x]
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hb' (hc.intervalIntegrable _ _)
    ((show Continuous (fun _ : ℝ => exp (-l * t / 2)) from continuous_const).intervalIntegrable _ _) he
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

end GaussianOrthoplex
