module

public import TiltMassBounds

@[expose] public section
namespace GaussianOrthoplex
open Real

private theorem interval_cost_comparison {t b l : ℝ} (ht : 0 < t) (hb : b ≤ t / 2)
    (hi : intervalObjective t b l ≤ 0) :
    t ^ 2 / 12 * (∫ x in (t / 2)..t, intervalWeight t l x) ≤
      t ^ 2 * (∫ x in b..(t / 2), intervalWeight t l x) := by
  have hc := continuous_intervalCost t l
  have hw (p : ℝ) : Continuous (fun x => p * intervalWeight t l x) := by
    unfold intervalWeight tiltWeight
    fun_prop
  have hn := interval_cost_negative ht (by linarith) hi
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable b (t / 2))
    (hc.intervalIntegrable (t / 2) t)] at hn
  have hs := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hb ((hw (-(t ^ 2))).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun x _ => intervalCost_lower ht l x)
  have hr := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (show t / 2 ≤ t by linarith)
    ((hw (t ^ 2 / 12)).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    (fun x hx => intervalCost_upper_half ht hx.1 l)
  rw [intervalIntegral.integral_const_mul] at hs hr
  linarith only [hs, hr, hn]

private theorem nonpositive_positive_tilt {t b l : ℝ} (ht : 0 < t) (hb : -2 * t ≤ b)
    (hb' : b ≤ t / 2) (hl : 0 ≤ l) (hi : intervalObjective t b l ≤ 0) :
    (t ^ 2 / 12 * (t / 4 * tiltWeight 0 t)) * exp (l * t / 4) ≤ t ^ 2 * (5 * t / 2) := by
  have hu := mul_le_mul_of_nonneg_left (interval_mass_upper_left ht hb hb' hl) (sq_nonneg t)
  have hd := mul_le_mul_of_nonneg_left (interval_mass_lower_right ht hl)
    (show 0 ≤ t ^ 2 / 12 by positivity)
  have he := (hd.trans (interval_cost_comparison ht hb' hi)).trans hu
  apply (mul_le_mul_iff_left₀ (exp_pos (-l * t / 2))).mp
  rw [mul_assoc _ (exp (l * t / 4)), ← exp_add,
    show l * t / 4 + -l * t / 2 = -l * t / 4 by ring]
  linarith only [he]

private theorem nonpositive_negative_tilt {t b l : ℝ} (ht : 0 < t) (hb : b ≤ t / 2)
    (hl : l ≤ 0) (hi : intervalObjective t b l ≤ 0) :
    (tiltMean t 0 (fun x => x ^ 2) * (t / 4 * tiltWeight 0 t)) * exp (-l * t / 4) ≤
      t ^ 2 * tiltIntegral t 0 (fun _ => 1) := by
  have hp := mul_le_mul_of_nonneg_left (interval_mass_lower_left ht hb hl)
    (tiltMean_zero_sq_pos ht).le
  have he := hp.trans (nonpositive_interval_mass_bound ht (by linarith) hi)
  linarith only [he]

private theorem exp_implies_bound {C D l t : ℝ} (hc : 0 < C) (ht : 0 < t)
    (he : C * exp (l * t / 4) ≤ D) : l < D / (C * (t / 4)) := by
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [hc, he, mul_le_mul_of_nonneg_left (add_one_le_exp (l * t / 4)) hc.le]

/-- Every nonpositive interval in the endpoint strip has its tilt in a fixed open interval. -/
theorem interval_tilt_bounded {t : ℝ} (ht : 0 < t) :
    ∃ L : ℝ, 0 < L ∧ ∀ b l : ℝ, -2 * t ≤ b → b ≤ t / 2 → intervalObjective t b l ≤ 0 →
      -L < l ∧ l < L := by
  let p := t ^ 2 * (5 * t / 2) / (t ^ 2 / 12 * (t / 4 * tiltWeight 0 t) * (t / 4))
  let n := t ^ 2 * tiltIntegral t 0 (fun _ => 1) /
    (tiltMean t 0 (fun x => x ^ 2) * (t / 4 * tiltWeight 0 t) * (t / 4))
  have hw := tiltWeight_pos 0 t
  have hr := tiltMean_zero_sq_pos ht
  refine ⟨|p| + |n| + 1, by positivity, ?_⟩
  intro b l hb hb' hi
  rcases le_total 0 l with hl | hl
  · have h : l < p := exp_implies_bound (by positivity) ht (nonpositive_positive_tilt ht hb hb' hl hi)
    constructor <;> linarith only [hl, h, le_abs_self p, abs_nonneg p, abs_nonneg n]
  · have h : -l < n := exp_implies_bound (by positivity) ht (nonpositive_negative_tilt ht hb' hl hi)
    constructor <;> linarith only [hl, h, le_abs_self n, abs_nonneg n, abs_nonneg p]

end GaussianOrthoplex
