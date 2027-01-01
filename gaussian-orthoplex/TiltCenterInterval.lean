module

public import TiltIntervalDefs
public import TiltEquilibrium

@[expose] public section
namespace GaussianOrthoplex
open Real

theorem intervalWeight_shift (h m α x : ℝ) :
    intervalWeight (h + m) (α + m) (x + m) =
      exp (-(α + m) * h - m ^ 2 / 2) * tiltWeight α x := by
  unfold intervalWeight tiltWeight
  rw [← exp_add, ← exp_add]
  congr 1
  ring

theorem intervalIntegral_shift (h m α : ℝ) (f : ℝ → ℝ) :
    (∫ x in (-h + m)..(h + m), f x * intervalWeight (h + m) (α + m) x) =
      exp (-(α + m) * h - m ^ 2 / 2) * tiltIntegral h α (fun x => f (x + m)) := by
  unfold tiltIntegral
  rw [← intervalIntegral.integral_comp_add_right
    (fun x => f x * intervalWeight (h + m) (α + m) x) (a := -h) (b := h) m,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  change f (x + m) * intervalWeight (h + m) (α + m) (x + m) = _
  rw [intervalWeight_shift]
  ring

theorem intervalA_shift {t b l h m α : ℝ} (ht : 0 < t) (htm : t = h + m)
    (hbm : b = -h + m) (hl : l = α + m) :
    intervalA t b l * tiltIntegral t 0 (fun _ => 1) =
      exp (-(α + m) * h - m ^ 2 / 2) * tiltIntegral h α (fun _ => 1) := by
  unfold intervalA
  rw [div_mul_cancel₀ _ (tiltIntegral_one_pos 0 ht).ne', htm, hbm, hl]
  simpa only [one_mul] using intervalIntegral_shift h m α (fun _ => 1)

theorem interval_equilibrium {t b l h m α : ℝ} (htm : t = h + m)
    (hbm : b = -h + m) (hl : l = α + m)
    (hs : (∫ x in b..t, (x * (x + t) - b * (b + t)) * ((x - t) * intervalWeight t l x)) = 0) :
    TiltEquilibrium h α (-3 * m) := by
  subst t b l
  have he : (∫ x in (-h + m)..(h + m),
      (x * (x + (h + m)) - (-h + m) * ((-h + m) + (h + m))) *
      ((x - (h + m)) * intervalWeight (h + m) (α + m) x)) =
      -exp (-(α + m) * h - m ^ 2 / 2) *
        tiltIntegral h α (fun x => (h ^ 2 - x ^ 2) * (x - -3 * m)) := by
    unfold tiltIntegral
    rw [← intervalIntegral.integral_comp_add_right (a := -h) (b := h) _ m,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [intervalWeight_shift]
    ring
  rw [he] at hs
  exact (mul_eq_zero.mp hs).resolve_left (neg_ne_zero.mpr (exp_pos _).ne')

end GaussianOrthoplex
