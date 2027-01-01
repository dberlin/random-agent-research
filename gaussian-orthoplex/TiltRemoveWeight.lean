module

public import TiltCovariance

@[expose] public section
namespace GaussianOrthoplex
open Real

private theorem tilt_crossing_split (h α b c u : ℝ) :
    tiltIntegral h α (fun x => (x ^ 2 - b ^ 2) * (x - u)) =
      (h ^ 2 - b ^ 2) * tiltIntegral h α (fun x => x - c) -
      tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * (x - c)) -
      (u - c) * tiltIntegral h α (fun x => x ^ 2 - b ^ 2) := by
  let f (x : ℝ) := (h ^ 2 - b ^ 2) * (x - c)
  let g (x : ℝ) := (h ^ 2 - x ^ 2) * (x - c)
  let k (x : ℝ) := (u - c) * (x ^ 2 - b ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hk : Continuous k := by unfold k; fun_prop
  have he : (fun x : ℝ => (x ^ 2 - b ^ 2) * (x - u)) = (fun x => f x - g x - k x) := by
    funext x
    unfold f g k
    ring
  rw [he, tiltIntegral_sub h α (hf.fun_sub hg) hk, tiltIntegral_sub h α hf hg]
  unfold f k g
  rw [tiltIntegral_const_mul h α (h ^ 2 - b ^ 2), tiltIntegral_const_mul h α (u - c)]

/-- Removing `h²-x²` from a nonnegatively tilted law cannot decrease the mean. -/
theorem TiltEquilibrium.le_mean {h α c : ℝ} (eqn : TiltEquilibrium h α c)
    (hh : 0 < h) (hα : 0 ≤ α) : c ≤ tiltMean h α (fun x => x) := by
  let b := √(tiltMean h α (fun x => x ^ 2))
  have hb : 0 ≤ b := sqrt_nonneg _
  have hb2 : b ^ 2 = tiltMean h α (fun x => x ^ 2) := sq_sqrt (tiltMean_sq_nonneg α hh)
  have hb_lt : b ^ 2 < h ^ 2 := hb2.trans_lt (tiltMean_sq_lt_radius α hh)
  have hz : tiltIntegral h α (fun x => x ^ 2 - b ^ 2) = 0 := by
    rw [tiltIntegral_sub h α (f := fun x => x ^ 2) (g := fun _ => b ^ 2)
      (by fun_prop) continuous_const, tiltIntegral_const, hb2]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (tiltIntegral_one_pos α hh).ne').symm
  have hp := tilt_crossing_nonneg hh.le hα hb
  unfold TiltEquilibrium at eqn
  rw [tilt_crossing_split h α b c, eqn, hz, mul_zero, sub_zero, sub_zero,
    tiltIntegral_sub h α (f := fun x => x) (g := fun _ => c) continuous_id' continuous_const,
    tiltIntegral_const] at hp
  exact (le_div_iff₀ (tiltIntegral_one_pos α hh)).mpr
    (sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (sub_pos.mpr hb_lt)))

end GaussianOrthoplex
