module

public import TiltStationarySigns

@[expose] public section
namespace GaussianOrthoplex

theorem tilt_parabola_parts (h α : ℝ) :
    α * tiltIntegral h α (fun x => h ^ 2 - x ^ 2) -
      tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * x) -
      2 * tiltIntegral h α (fun x => x) = 0 := by
  let p (x : ℝ) := h ^ 2 - x ^ 2
  let g (x : ℝ) := α * p x - p x * x
  have hc : Continuous g := by unfold g p; fun_prop
  have hd (x : ℝ) : HasDerivAt (fun z => (h ^ 2 - z ^ 2) * tiltWeight α z)
      ((g x - 2 * x) * tiltWeight α x) x := by
    exact ((((hasDerivAt_id' x).fun_pow 2).const_sub (h ^ 2)).fun_mul
      (hasDerivAt_tiltWeight α x)).congr_deriv (by unfold g p; ring)
  have h0 : tiltIntegral h α (fun x => g x - 2 * x) = 0 := by
    have hi : Continuous (fun x => (g x - 2 * x) * tiltWeight α x) := by
      unfold tiltWeight
      fun_prop
    unfold tiltIntegral
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hi.intervalIntegrable _ _)]
    ring
  rw [tiltIntegral_sub h α hc (g := fun x => 2 * x) (by fun_prop), tiltIntegral_const_mul h α 2] at h0
  unfold g at h0
  have hp : Continuous p := by unfold p; fun_prop
  rw [tiltIntegral_sub h α (f := fun x => α * p x) (g := fun x => p x * x)
    (by fun_prop) (by fun_prop), tiltIntegral_const_mul] at h0
  exact h0

private theorem tilt_parabola_first_expand (h α : ℝ) :
    tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * x) =
      h ^ 2 * tiltIntegral h α (fun x => x) - tiltIntegral h α (fun x => x ^ 3) := by
  have he : (fun x : ℝ => (h ^ 2 - x ^ 2) * x) = (fun x => h ^ 2 * x - x ^ 3) := by
    funext x
    ring
  rw [he, tiltIntegral_sub h α (f := fun x => h ^ 2 * x) (g := fun x => x ^ 3)
    (by fun_prop) (by fun_prop), tiltIntegral_const_mul]

/-- Negative tilt forces a negative cubic moment. Combining it with integration by parts
bounds the tilt directly, without singular endpoint terms. -/
theorem TiltEquilibrium.negative_tilt_bound {h α c : ℝ} (eqn : TiltEquilibrium h α c)
    (hh : 0 < h) (hc : c < 0) : α * h ^ 2 ≤ c * (h ^ 2 + 2) := by
  have hα := (eqn.neg_iff hh).mp hc
  have hcub := tiltIntegral_odd_pos hh (neg_pos.mpr hα) (f := fun x => x ^ 3)
    (by fun_prop) (by intro x; ring) (fun x hx => pow_nonneg hx.1 3) (pow_pos (half_pos hh) 3)
  rw [tiltIntegral_odd_flip h α (f := fun x => x ^ 3) (by intro x; ring)] at hcub
  have hi := tilt_parabola_parts h α
  have he := tilt_parabola_first_expand h α
  rw [eqn.weighted_first] at hi he
  apply (mul_le_mul_iff_left₀ (tiltIntegral_parabola_pos α hh)).mp
  linarith only [hcub, he, congrArg (fun z => h ^ 2 * z) hi]

end GaussianOrthoplex
