module

public import TiltParabolaParts
public import TiltMassComparison

@[expose] public section
namespace GaussianOrthoplex
open Real

private theorem positive_midpoint_mass {h m α A : ℝ} (hh : 0 < h) (hm : 0 < m)
    (he : A * tiltIntegral (h + m) 0 (fun _ => 1) =
      exp (-(α + m) * h - m ^ 2 / 2) * tiltIntegral h α (fun _ => 1)) :
    h * (-(α + m) * h - m ^ 2 / 2 + 1) ≤ (h + m) * A := by
  let z := -(α + m) * h - m ^ 2 / 2
  have h₁ := tilt_mass_scale_le hh.le (le_add_of_nonneg_right hm.le)
  have h₂ := tilt_mass_minimal α hh.le
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (add_pos hh hm).le)
  apply le_trans (mul_le_mul_of_nonneg_left (add_one_le_exp z) hh.le)
  apply (mul_le_mul_iff_left₀ (tiltIntegral_one_pos 0 (add_pos hh hm))).mp
  rw [mul_assoc (h + m) A, he]
  change h * exp z * _ ≤ (h + m) * (exp z * _)
  linarith only [mul_le_mul_of_nonneg_left h₃ (exp_pos z).le]

private theorem positive_midpoint_gap {h m r : ℝ} (hh : 0 < h) (hm : 0 < m) (hmh : m < h)
    (hr : (h + m) ^ 2 / ((h + m) ^ 2 + 3) ≤ r) :
    h ^ 2 - m ^ 2 < r * (2 * h ^ 2 - m * h / 2 + 5) := by
  have hr' := (div_le_iff₀ (by positivity)).mp hr
  have hb : h ^ 2 - m * h / 2 + m ^ 2 > 0 := by
    linarith only [sq_nonneg (h - m), sq_pos_of_pos hh, sq_pos_of_pos hm]
  have hu : 0 < 2 * h ^ 2 - m * h / 2 + 5 := by
    linarith only [mul_lt_mul_of_pos_right hmh hh, sq_pos_of_pos hh]
  apply (mul_lt_mul_iff_left₀ (show 0 < (h + m) ^ 2 + 3 by positivity)).mp
  have hp := mul_le_mul_of_nonneg_right hr' hu.le
  linarith only [hp, mul_pos (sq_pos_of_pos (add_pos hh hm)) hb,
    sq_pos_of_pos hh, sq_pos_of_pos hm, mul_pos hh hm]

/-- No stationary interval has positive midpoint. The first-order bound for `exp` suffices;
there is no need to differentiate a logarithm of the interval mass. -/
theorem positive_midpoint_impossible {h m α A : ℝ} (hh : 0 < h) (hm : 0 < m)
    (eqn : TiltEquilibrium h α (-3 * m))
    (he : A * tiltIntegral (h + m) 0 (fun _ => 1) =
      exp (-(α + m) * h - m ^ 2 / 2) * tiltIntegral h α (fun _ => 1))
    (hb : m * (h - m) = tiltMean (h + m) 0 (fun x => x ^ 2) * (A - 1)) : False := by
  have ha := eqn.negative_tilt_bound hh (by linarith)
  have hl := positive_midpoint_mass hh hm he
  have hc : m * (2 * h ^ 2 - m * h / 2 + 5) ≤ (h + m) * (A - 1) := by
    linarith only [ha, hl]
  have hmh : m < h := by linarith only [eqn.lower hh, hm]
  have hg := positive_midpoint_gap hh hm hmh (tiltMean_zero_sq_bounds (add_pos hh hm)).1
  have hp := tiltMean_zero_sq_pos (add_pos hh hm)
  linarith only [mul_lt_mul_of_pos_left hg hm, mul_le_mul_of_nonneg_left hc hp.le,
    congrArg (fun z => (h + m) * z) hb]

end GaussianOrthoplex
