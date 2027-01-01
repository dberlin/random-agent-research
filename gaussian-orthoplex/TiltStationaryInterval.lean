module

public import TiltCenteredObjective
public import TiltObjectiveDerivative
public import TiltNegativeMidpoint
public import TiltPositiveMidpoint

@[expose] public section
namespace GaussianOrthoplex

theorem intervalA_center {t : ℝ} (ht : 0 < t) : intervalA t (-t) 0 = 1 := by
  have h := div_self (tiltIntegral_one_pos 0 ht).ne'
  simpa [intervalA, intervalWeight, tiltIntegral] using h

theorem intervalObjective_center {t : ℝ} (ht : 0 < t) : intervalObjective t (-t) 0 = 0 := by
  rw [intervalObjective_shift (m := 0) (α := 0) ht ht (by ring) (by ring) (by ring),
    intervalA_center ht]
  have h₀ := tiltIntegral_odd_flip t 0 (f := fun x => x) (by intro x; rfl)
  rw [neg_zero] at h₀
  have hm : tiltMean t 0 (fun x => x) = 0 := by
    unfold tiltMean
    rw [show tiltIntegral t 0 (fun x => x) = 0 by linarith only [h₀], zero_div]
  rw [hm]
  ring

private theorem stationary_midpoint_zero {t b l h m α : ℝ} (ht : 0 < t) (hh : 0 < h)
    (htm : t = h + m) (hbm : b = -h + m) (hl : l = α + m)
    (hb : b * (b + t) = 2 * tiltMean t 0 (fun x => x ^ 2) * (1 - intervalA t b l))
    (eqn : TiltEquilibrium h α (-3 * m)) (hn : intervalObjective t b l ≤ 0) : m = 0 := by
  rcases lt_trichotomy m 0 with hm | hm | hm
  · have ha := intervalA_pos ht (show b < t by linarith) l
    have hs : -m * (t + 2 * -m) = tiltMean t 0 (fun x => x ^ 2) * (1 - intervalA t b l) := by
      rw [show b = -t + 2 * m by linarith] at hb ⊢
      linarith only [hb]
    have eqn' : TiltEquilibrium (t + -m) α (3 * -m) := by
      rw [show t + -m = h by linarith, show 3 * -m = -3 * m by ring]
      exact eqn
    have hp := negative_midpoint_positive ht (neg_pos.mpr hm) ha hs eqn'
    rw [show t + -m = h by linarith] at hp
    rw [intervalObjective_shift ht hh htm hbm hl] at hn
    exact False.elim ((not_le.mpr (mul_pos ha (by linarith only [hp]))) hn)
  · exact hm
  · have he := intervalA_shift ht htm hbm hl
    have heq : m * (h - m) = tiltMean t 0 (fun x => x ^ 2) * (intervalA t b l - 1) := by
      rw [htm, hbm] at hb ⊢
      linarith only [hb]
    rw [htm] at he heq
    exact False.elim (positive_midpoint_impossible hh hm eqn he heq)

/-- A nonpositive interior local minimum must be the centered, untilted interval. -/
theorem stationary_interval_unique {t b l : ℝ} (ht : 0 < t) (hbt : b < t)
    (hn : intervalObjective t b l ≤ 0)
    (hminb : IsLocalMin (fun y => intervalObjective t y l) b)
    (hminl : IsLocalMin (intervalObjective t b) l) : b = -t ∧ l = 0 := by
  have hq := (tiltIntegral_one_pos 0 ht).ne'
  have hb := hminb.hasDerivAt_eq_zero (hasDerivAt_objective_lower t b l)
  have hw := (intervalWeight_pos t l b).ne'
  have he := sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp hb).resolve_right hq)).resolve_left
    (neg_ne_zero.mpr hw))
  have hd := hminl.hasDerivAt_eq_zero (hasDerivAt_objective_tilt hbt.le l)
  have hs := (div_eq_zero_iff.mp hd).resolve_right hq
  simp_rw [← he] at hs
  let m := (t + b) / 2
  let h := (t - b) / 2
  let α := l - m
  have hh : 0 < h := half_pos (sub_pos.mpr hbt)
  have htm : t = h + m := by unfold h m; ring
  have hbm : b = -h + m := by unfold h m; ring
  have hl : l = α + m := by unfold α; ring
  have eqn := interval_equilibrium htm hbm hl hs
  have hm := stationary_midpoint_zero ht hh htm hbm hl he eqn hn
  have ha := (eqn.zero_iff hh).mp (by rw [hm, mul_zero])
  constructor <;> linarith only [hm, ha, htm, hbm, hl]

end GaussianOrthoplex
