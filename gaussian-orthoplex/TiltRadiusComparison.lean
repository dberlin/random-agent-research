module

public import TiltRadiusBounds

@[expose] public section
namespace GaussianOrthoplex

theorem tiltMean_sq_le_radius (α : ℝ) {h : ℝ} (hh : 0 < h) :
    tiltMean h α (fun x => x ^ 2) ≤ h ^ 2 := by
  have hl : 0 ≤ ∫ x in (-h)..h, ((-1) * x ^ 2 - -(h ^ 2)) * tiltWeight α x := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    exact mul_nonneg (by linarith only [sq_le_sq' hx.1 hx.2]) (tiltWeight_pos α x).le
  rw [tiltIntegral_sq_sub] at hl
  apply (div_le_iff₀ (tiltIntegral_one_pos α hh)).mpr
  linarith only [hl]

/-- Increasing the symmetric cutoff increases the second moment, even after a fixed tilt. -/
theorem tiltMean_sq_mono (α : ℝ) {t h : ℝ} (ht : 0 < t) (hth : t ≤ h) :
    tiltMean t α (fun x => x ^ 2) ≤ tiltMean h α (fun x => x ^ 2) := by
  let r := tiltMean t α (fun x => x ^ 2)
  have hr : r ≤ t ^ 2 := tiltMean_sq_le_radius α ht
  let f (x : ℝ) := (1 * x ^ 2 - r) * tiltWeight α x
  have hf : Continuous f := by
    unfold f tiltWeight
    fun_prop
  have hin : (∫ x in (-t)..t, f x) = 0 := by
    unfold f
    rw [tiltIntegral_sq_sub, one_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (tiltIntegral_one_pos α ht).ne').symm
  have hleft : 0 ≤ ∫ x in (-h)..(-t), f x := by
    apply intervalIntegral.integral_nonneg (neg_le_neg hth)
    intro x hx
    have hs := sq_le_sq' (show -(-x) ≤ t by linarith [hx.2, ht]) (show t ≤ -x by linarith [hx.2])
    exact mul_nonneg (by linarith only [hr, hs]) (tiltWeight_pos α x).le
  have hright : 0 ≤ ∫ x in t..h, f x := by
    apply intervalIntegral.integral_nonneg hth
    intro x hx
    exact mul_nonneg (by linarith only [hr, pow_le_pow_left₀ ht.le hx.1 2]) (tiltWeight_pos α x).le
  have hall : 0 ≤ ∫ x in (-h)..h, f x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-h) t)
      (hf.intervalIntegrable t h), ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-h) (-t)) (hf.intervalIntegrable (-t) t), hin, add_zero]
    exact add_nonneg hleft hright
  unfold f at hall
  rw [tiltIntegral_sq_sub, one_mul] at hall
  exact (le_div_iff₀ (tiltIntegral_one_pos α (ht.trans_le hth))).mpr (sub_nonneg.mp hall)

/-- The boundary-density formula for the second moment on a centered Gaussian interval. -/
theorem tiltMean_zero_sq_boundary {h : ℝ} (hh : 0 < h) :
    tiltMean h 0 (fun x => x ^ 2) =
      1 - 2 * h * tiltWeight 0 h / tiltIntegral h 0 (fun _ => 1) := by
  have hd (x : ℝ) : HasDerivAt (fun z => z * tiltWeight 0 z)
      (((-1) * x ^ 2 - (-1)) * tiltWeight 0 x) x := by
    exact ((hasDerivAt_id' x).fun_mul (hasDerivAt_tiltWeight 0 x)).congr_deriv (by ring)
  have hc : Continuous (fun x => ((-1) * x ^ 2 - (-1)) * tiltWeight 0 x) := by
    unfold tiltWeight
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable (-h) h)
  have hs : tiltWeight 0 (-h) = tiltWeight 0 h := by simp [tiltWeight]
  rw [tiltIntegral_sq_sub, hs] at he
  apply (div_eq_iff (tiltIntegral_one_pos 0 hh).ne').mpr
  rw [sub_mul, div_mul_cancel₀ _ (tiltIntegral_one_pos 0 hh).ne']
  linarith only [he]

end GaussianOrthoplex
