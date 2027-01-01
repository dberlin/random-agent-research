module

public import SymmetricTilt

@[expose] public section
namespace GaussianOrthoplex
open Set

/-- Pair opposite points before integrating over the radius. -/
theorem integral_symmetric_pair {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    (∫ x in (-a)..a, f x) = ∫ x in (0 : ℝ)..a, f x + f (-x) := by
  rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
    ((show Continuous (fun x => f (-x)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

theorem hasDerivAt_tiltWeight (α x : ℝ) :
    HasDerivAt (tiltWeight α) (tiltWeight α x * (α - x)) x := by
  have d := hasDerivAt_id' x
  unfold tiltWeight
  exact ((d.const_mul α).fun_sub ((d.fun_pow 2).div_const 2)).exp.congr_deriv (by ring)

private theorem gaussian_primitive_nonneg {g : ℝ → ℝ} (hg : Continuous g)
    {h : ℝ} (hh : 0 ≤ h) (hp : ∀ a ∈ Icc 0 h, 0 ≤ ∫ x in (0 : ℝ)..a, g x) :
    0 ≤ ∫ x in (0 : ℝ)..h, tiltWeight 0 x * g x := by
  let P (a : ℝ) := ∫ x in (0 : ℝ)..a, g x
  have hd (a : ℝ) : HasDerivAt P (g a) a :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have dg : Continuous (fun x => tiltWeight 0 x * (0 - x)) :=
    (continuous_tiltWeight 0).mul (continuous_const.sub continuous_id)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := tiltWeight 0) (v := P) (u' := fun x => tiltWeight 0 x * (0 - x)) (v' := g)
    (fun x _ => hasDerivAt_tiltWeight 0 x) (fun x _ => hd x)
    (dg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hzero : P 0 = 0 := intervalIntegral.integral_same
  rw [hzero, mul_zero, sub_zero]
  refine sub_nonneg.mpr (le_trans ?_ (mul_nonneg (tiltWeight_pos 0 h).le (hp h ⟨hh, le_rfl⟩)))
  rw [← neg_nonneg, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_nonneg hh
  intro x hx
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (tiltWeight_pos 0 x).le (sub_nonpos.mpr hx.1)) (hp x hx))

/-- Testing every centered interval suffices to test the truncated Gaussian. -/
theorem gaussian_of_symmetric_integral_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    {h : ℝ} (hh : 0 ≤ h) (hp : ∀ a ∈ Icc 0 h, 0 ≤ ∫ x in (-a)..a, f x) :
    0 ≤ ∫ x in (-h)..h, f x * tiltWeight 0 x := by
  have hg : Continuous (fun x => f x + f (-x)) := by fun_prop
  have hc : Continuous (fun x => f x * tiltWeight 0 x) := hf.mul (continuous_tiltWeight 0)
  rw [integral_symmetric_pair hc]
  have aux := gaussian_primitive_nonneg hg hh (fun a ha => by
    rw [← integral_symmetric_pair hf]
    exact hp a ha)
  refine aux.trans_eq (intervalIntegral.integral_congr ?_)
  intro x _
  have he : tiltWeight 0 (-x) = tiltWeight 0 x := by simp [tiltWeight]
  change tiltWeight 0 x * (f x + f (-x)) = f x * tiltWeight 0 x + f (-x) * tiltWeight 0 (-x)
  rw [he]
  ring

end GaussianOrthoplex
