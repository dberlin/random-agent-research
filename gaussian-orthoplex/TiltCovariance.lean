module

public import TiltEquilibrium

@[expose] public section
namespace GaussianOrthoplex
open Real Set

private theorem tanh_increasing : Monotone tanh := by
  intro x y h
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (cosh_pos x) (cosh_pos y)]
  have hpos := sinh_nonneg_iff.mpr (sub_nonneg.mpr h)
  rw [sinh_sub] at hpos
  linarith only [hpos]

private theorem radial_first_mono {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (fun x => x * tanh (α * x)) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have ht : 0 ≤ tanh (α * x) := by
    simpa only [tanh_zero] using tanh_increasing (mul_nonneg hα hx')
  exact mul_le_mul hxy (tanh_increasing (mul_le_mul_of_nonneg_left hxy hα)) ht hy

private theorem radial_first_pair (α x : ℝ) :
    x * (tiltWeight α x - tiltWeight α (-x)) =
      x * tanh (α * x) * (tiltWeight α x + tiltWeight α (-x)) := by
  have ht : tanh (α * x) * (exp (α * x) + exp (-(α * x))) =
      exp (α * x) - exp (-(α * x)) := by
    rw [tanh_eq, div_mul_cancel₀ _ (by positivity)]
  unfold tiltWeight
  rw [mul_neg, neg_sq, sub_eq_add_neg (α * x) (x ^ 2 / 2),
    sub_eq_add_neg (-(α * x)) (x ^ 2 / 2), exp_add (α * x), exp_add (-(α * x))]
  linear_combination -x * exp (-(x ^ 2 / 2)) * ht

/-- The sign changes of the two paired factors agree at any nonnegative crossing radius. -/
theorem tilt_crossing_nonneg {h α b : ℝ} (hh : 0 ≤ h) (hα : 0 ≤ α) (hb : 0 ≤ b) :
    0 ≤ tiltIntegral h α (fun x => (x ^ 2 - b ^ 2) * (x - b * tanh (α * b))) := by
  let c := b * tanh (α * b)
  let f (x : ℝ) := (x ^ 2 - b ^ 2) * (x - c) * tiltWeight α x
  have hf : Continuous f := by unfold f tiltWeight; fun_prop
  change 0 ≤ ∫ x in (-h)..h, f x
  rw [integral_symmetric_pair hf]
  apply intervalIntegral.integral_nonneg hh
  intro x hx
  have hp : 0 ≤ (x ^ 2 - b ^ 2) * (x * tanh (α * x) - c) := by
    rcases le_total b x with hl | hl
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hb hl 2))
        (sub_nonneg.mpr (radial_first_mono hα hb hx.1 hl))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx.1 hl 2))
        (sub_nonpos.mpr (radial_first_mono hα hx.1 hb hl))
  have hsum := add_pos (tiltWeight_pos α x) (tiltWeight_pos α (-x))
  refine (mul_nonneg hp hsum.le).trans_eq ?_
  unfold f
  linear_combination -(x ^ 2 - b ^ 2) * radial_first_pair α x

end GaussianOrthoplex
