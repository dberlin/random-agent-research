module
public import Waves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
namespace CriticalMemory
noncomputable section
open Real

private lemma cosine_remainder (u : ℝ) : |cos u - (1 - u^2/2)| ≤ |u|^3 / 2 := by
  rcases le_total |u| 1 with hu | hu
  · have hp : |u|^4 ≤ |u|^3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (by positivity) hu
    linarith only [cos_bound hu, hp, show 0 ≤ |u|^3 by positivity]
  · rw [abs_of_nonneg (sub_nonneg.mpr one_sub_sq_div_two_le_cos)]
    have hp := mul_le_mul_of_nonneg_left hu (sq_nonneg |u|)
    rw [sq_abs] at hp
    rw [pow_succ |u| 2, sq_abs]
    linarith only [hp, cos_le_one u]

private lemma translated_cosine (t u : ℝ) :
    |cos (t - u) - (cos t + sin t * u - cos t * u^2/2)| ≤ |u|^3 := by
  rw [cos_sub, show cos t * cos u + sin t * sin u - (cos t + sin t * u - cos t * u^2/2) =
      cos t * (cos u - (1 - u^2/2)) + sin t * (sin u - u) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm (sin u)]
  have hcos := mul_le_of_le_one_left (abs_nonneg (cos u - (1 - u^2/2))) (abs_cos_le_one t)
  have hsin := mul_le_of_le_one_left (abs_nonneg (u - sin u)) (abs_sin_le_one t)
  linarith only [hcos, hsin, cosine_remainder u, abs_sub_sin_le u, show 0 ≤ |u|^3 by positivity]

/-- At either reflecting endpoint the first derivative vanishes, so the price
of replacing the translated level by the endpoint is quadratic. -/
private lemma endpoint_error (k : ℕ) (h d v : ℝ) (hs : sin (freq k * (d / h)) = 0) :
    |wave k h d - wave k h v| ≤ (freq k ^ 2 / 2) / h^2 * (v - d)^2 := by
  let t := freq k * (d / h)
  let u := freq k * ((v - d) / h)
  change |cos t - cos (freq k * (v / h))| ≤ _
  rw [show freq k * (v / h) = t + u by dsimp [t, u]; ring, cos_add, show sin t = 0 from hs,
      zero_mul, sub_zero, show cos t - cos t * cos u = cos t * (1 - cos u) by ring, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one t)).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one u))]
  calc
    _ ≤ u^2 / 2 := by linarith only [one_sub_sq_div_two_le_cos (x := u)]
    _ = _ := by dsimp [u]; ring

private lemma clipping_error (k : ℕ) {h : ℝ} (hh : 0 < h) (c y : ℝ) :
    |wave k h (clip h (c - y)) - wave k h (c - y)| ≤
      (freq k ^ 2 / 2) / h^2 * (max 0 (y - c)^2 + max 0 (c - y - h)^2) := by
  unfold clip
  rcases le_total c y with hy | hy
  · rw [max_eq_left (sub_nonpos.mpr hy), min_eq_right hh.le,
        max_eq_right (sub_nonneg.mpr hy), max_eq_left (by linarith : c - y - h ≤ 0),
        zero_pow (by decide : 2 ≠ 0), add_zero, ← neg_sub c y, neg_sq]
    simpa only [sub_zero] using endpoint_error k h 0 (c - y) (by simp)
  rw [max_eq_right (sub_nonneg.mpr hy), max_eq_left (sub_nonpos.mpr hy),
      zero_pow (by decide : 2 ≠ 0), zero_add]
  rcases le_total (c - y) h with hv | hv
  · rw [min_eq_right hv, sub_self, abs_zero]
    positivity
  · rw [min_eq_left hv, max_eq_right (sub_nonneg.mpr hv)]
    exact endpoint_error k h h (c - y) (by rw [div_self hh.ne', mul_one, freq, mul_comm, sin_nat_mul_pi])

private def quadratic (k : ℕ) (h c y : ℝ) : ℝ :=
  wave k h c + (sin (freq k * (c / h)) * freq k / h) * y +
    (-wave k h c * freq k ^ 2 / (2 * h^2)) * y^2

private lemma quadratic_error (k : ℕ) {h : ℝ} (hh : 0 < h) (c y : ℝ) :
    |wave k h (c - y) - quadratic k h c y| ≤ (1 / h^3) * |freq k * y|^3 := by
  have he := translated_cosine (freq k * (c / h)) (freq k * y / h)
  rw [abs_div, abs_of_pos hh, div_pow] at he
  unfold quadratic wave
  rw [show freq k * ((c - y) / h) = freq k * (c / h) - freq k * y / h by ring]
  convert he using 1 <;> ring_nf

private lemma mean_error (p : Source) (f g r : Letter → ℝ) (he : ∀ x, |f x - g x| ≤ r x) :
    |mean p f - mean p g| ≤ mean p r := by
  unfold mean
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_pos (mass_pos p x)]
  exact mul_le_mul_of_nonneg_left (he x) (mass_pos p x).le

/-- The constant combines a third absolute moment for the free translation
and the curvature bound for the two reflecting endpoints. -/
theorem cosine_step (p : Source) (hc : mean p (z p) = 0) (k : ℕ) : StepEstimate p k := by
  let B := mean p (fun x => |freq k * z p x|^3)
  let A := max B (freq k ^ 2 / 2)
  refine ⟨A, (show 0 ≤ freq k ^ 2 / 2 by positivity).trans (le_max_right _ _), ?_⟩
  intro h hh c _
  have hpos : 0 < h := zero_lt_one.trans_le hh
  let loss := fun x => max 0 (z p x - c)^2 + max 0 (c - z p x - h)^2
  have hq : mean p (fun x => quadratic k h c (z p x)) = (1 - decay p k / h^2) * wave k h c := by
    unfold quadratic
    rw [mean_add, mean_add, mean_const, mean_mul, hc, mean_mul]
    unfold decay variance
    ring
  have he := mean_error p (fun x => wave k h (clip h (c - z p x)))
    (fun x => quadratic k h c (z p x))
    (fun x => (1 / h^3) * |freq k * z p x|^3 + A / h^2 * loss x) (fun x => by
      refine (abs_sub_le _ (wave k h (c - z p x)) _).trans ?_
      rw [add_comm ((1 / h^3) * _)]
      refine add_le_add ((clipping_error k hpos c (z p x)).trans ?_) (quadratic_error k hpos c (z p x))
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right B _) (sq_nonneg h))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [hq, mean_add, mean_mul, mean_mul] at he
  exact he.trans (add_le_add (by
    rw [one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (le_max_left B _) (by positivity)) le_rfl)

end
end CriticalMemory
