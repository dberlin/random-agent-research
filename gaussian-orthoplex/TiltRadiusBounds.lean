module

public import TiltSymmetricTransfer
public import TiltQuadratic

@[expose] public section
namespace GaussianOrthoplex

/-- Center a weighted second moment by a constant. -/
theorem tiltIntegral_sq_sub (h α p q : ℝ) :
    (∫ x in (-h)..h, (p * x ^ 2 - q) * tiltWeight α x) =
      p * tiltIntegral h α (fun x => x ^ 2) - q * tiltIntegral h α (fun _ => 1) := by
  simpa [tiltIntegral, sub_eq_add_neg] using
    integral_quadratic_mul h p 0 (-q) (continuous_tiltWeight α)

/-- The primitive `(x³ − h²x) exp(−x²/2)` vanishes at both endpoints. -/
private theorem radius_fourth_identity (h : ℝ) :
    (∫ x in (-h)..h, ((3 + h ^ 2) * x ^ 2 - h ^ 2 - x ^ 4) * tiltWeight 0 x) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun z => (z ^ 3 - h ^ 2 * z) * tiltWeight 0 z)
      (((3 + h ^ 2) * x ^ 2 - h ^ 2 - x ^ 4) * tiltWeight 0 x) x := by
    have d := hasDerivAt_id' x
    exact (((d.fun_pow 3).fun_sub (d.const_mul (h ^ 2))).fun_mul
      (hasDerivAt_tiltWeight 0 x)).congr_deriv (by ring)
  have hc : Continuous (fun x => ((3 + h ^ 2) * x ^ 2 - h ^ 2 - x ^ 4) * tiltWeight 0 x) :=
    Continuous.mul (by fun_prop) (continuous_tiltWeight 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  ring

/-- Bounding `x⁴` by zero and by `h²x²` in the same identity gives both estimates. -/
theorem tiltMean_zero_sq_bounds {h : ℝ} (hh : 0 < h) :
    h ^ 2 / (h ^ 2 + 3) ≤ tiltMean h 0 (fun x => x ^ 2) ∧
      tiltMean h 0 (fun x => x ^ 2) ≤ h ^ 2 / 3 := by
  have hc (p : ℝ) : Continuous (fun x => (p * x ^ 2 - h ^ 2) * tiltWeight 0 x) :=
    Continuous.mul (by fun_prop) (continuous_tiltWeight 0)
  have hf : Continuous (fun x => ((3 + h ^ 2) * x ^ 2 - h ^ 2 - x ^ 4) * tiltWeight 0 x) :=
    Continuous.mul (by fun_prop) (continuous_tiltWeight 0)
  have hz := tiltIntegral_one_pos 0 hh
  have hle : -h ≤ h := by linarith
  unfold tiltMean
  constructor
  · have hl := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle (hf.intervalIntegrable _ _)
      ((hc (3 + h ^ 2)).intervalIntegrable _ _) (fun x _ =>
        mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity : 0 ≤ x ^ 4))
          (tiltWeight_pos 0 x).le)
    rw [radius_fourth_identity, tiltIntegral_sq_sub] at hl
    apply (div_le_div_iff₀ (by positivity) hz).mpr
    linarith only [hl]
  · have hu := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle ((hc 3).intervalIntegrable _ _)
      (hf.intervalIntegrable _ _) (fun x hx => mul_le_mul_of_nonneg_right
        (by linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (sq_le_sq' hx.1 hx.2))])
        (tiltWeight_pos 0 x).le)
    rw [radius_fourth_identity, tiltIntegral_sq_sub] at hu
    apply (div_le_div_iff₀ hz (by norm_num)).mpr
    linarith only [hu]

theorem tiltMean_zero_sq_pos {h : ℝ} (hh : 0 < h) :
    0 < tiltMean h 0 (fun x => x ^ 2) :=
  lt_of_lt_of_le (by positivity) (tiltMean_zero_sq_bounds hh).1

end GaussianOrthoplex
