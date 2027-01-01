module

public import TiltGaussianMoment
public import TiltRemoveWeight
public import TiltOddSign

@[expose] public section
namespace GaussianOrthoplex

private theorem negative_midpoint_small {t s A r : ℝ} (ht : 0 < t) (hs : 0 < s)
    (ha : 0 < A) (hr : 0 < r) (hr' : r ≤ t ^ 2 / 3)
    (hb : s * (t + 2 * s) = r * (1 - A)) : 4 * s < t := by
  by_contra! h
  have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4 * s + 3 * t by positivity)
  linarith only [hp, hb, hr', mul_pos hr ha, sq_pos_of_pos ht]

private theorem negative_midpoint_algebra {t s A r M V : ℝ} (hs : 0 < s) (hst : 4 * s < t)
    (hb : s * (t + 2 * s) = r * (1 - A)) (hm : 3 * s ≤ M) (hv : r + M ^ 2 / 3 ≤ V) :
    0 < V + (t - 2 * s) * M + s ^ 2 - t * s - 2 * r + r * A := by
  have h₁ := pow_le_pow_left₀ (show 0 ≤ 3 * s by positivity) hm 2
  have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ t - 2 * s by linarith)
  linarith only [h₁, h₂, hv, hb, mul_pos hs (sub_pos.mpr hst)]

/-- At a stationary interval with midpoint `-s < 0` the normalized objective `I/A`
is strictly positive. The mass equation is (3) after cancellation of the factor two. -/
theorem negative_midpoint_positive {t s α A : ℝ} (ht : 0 < t) (hs : 0 < s) (ha : 0 < A)
    (hb : s * (t + 2 * s) = tiltMean t 0 (fun x => x ^ 2) * (1 - A))
    (eqn : TiltEquilibrium (t + s) α (3 * s)) :
    0 < tiltMean (t + s) α (fun x => x ^ 2) + (t - 2 * s) * tiltMean (t + s) α (fun x => x) +
      s ^ 2 - t * s - 2 * tiltMean t 0 (fun x => x ^ 2) + tiltMean t 0 (fun x => x ^ 2) * A := by
  have hh := add_pos ht hs
  have hα : 0 < α := (eqn.pos_iff hh).mp (by positivity)
  have hst := negative_midpoint_small ht hs ha (tiltMean_zero_sq_pos ht)
    (tiltMean_zero_sq_bounds ht).2 hb
  have hr := tiltMean_sq_mono 0 ht (le_add_of_nonneg_right hs.le)
  exact negative_midpoint_algebra hs hst hb (eqn.le_mean hh hα.le)
    ((add_le_add_left hr _).trans (tiltedGaussian_moment α hh))

end GaussianOrthoplex
