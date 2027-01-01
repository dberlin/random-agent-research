module

public import TiltIntervalDerivative

@[expose] public section
namespace GaussianOrthoplex

private theorem derivative_lower_endpoint {f : ℝ → ℝ} (hf : Continuous f) (t b : ℝ) :
    HasDerivAt (fun y => ∫ x in y..t, f x) (-f b) b :=
  intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem hasDerivAt_objective_lower (t b l : ℝ) :
    HasDerivAt (fun y => intervalObjective t y l)
      (-(intervalWeight t l b) * (b * (b + t) - 2 * tiltMean t 0 (fun x => x ^ 2) *
        (1 - intervalA t b l)) / tiltIntegral t 0 (fun _ => 1)) b := by
  let r := tiltMean t 0 (fun x => x ^ 2)
  let q := tiltIntegral t 0 (fun _ => 1)
  have ha : HasDerivAt (fun y => intervalA t y l) (-intervalWeight t l b / q) b :=
    (derivative_lower_endpoint (continuous_intervalWeight t l) t b).div_const q
  have hc : Continuous (fun x => (x * (x + t) - 2 * r) * intervalWeight t l x) := by
    unfold intervalWeight tiltWeight
    fun_prop
  exact (((derivative_lower_endpoint hc t b).div_const q).fun_add
    ((ha.fun_pow 2).const_mul r)).congr_deriv (by unfold q r; ring)

theorem hasDerivAt_objective_tilt {t b : ℝ} (hb : b ≤ t) (l : ℝ) :
    HasDerivAt (intervalObjective t b)
      ((∫ x in b..t, (x * (x + t) - 2 * tiltMean t 0 (fun y => y ^ 2) *
        (1 - intervalA t b l)) * ((x - t) * intervalWeight t l x)) / tiltIntegral t 0 (fun _ => 1)) l := by
  let r := tiltMean t 0 (fun x => x ^ 2)
  let q := tiltIntegral t 0 (fun _ => 1)
  let f (x : ℝ) := (x * (x + t) - 2 * r) * ((x - t) * intervalWeight t l x)
  let g (x : ℝ) := 2 * r * intervalA t b l * ((x - t) * intervalWeight t l x)
  have hf : Continuous f := by unfold f intervalWeight tiltWeight; fun_prop
  have hg : Continuous g := by unfold g intervalWeight tiltWeight; fun_prop
  have he : (∫ x in b..t, (x * (x + t) - 2 * r * (1 - intervalA t b l)) *
      ((x - t) * intervalWeight t l x)) = (∫ x in b..t, f x) + (∫ x in b..t, g x) := by
    rw [← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [f, g]
    ring
  have hd := hasDerivAt_intervalMoment hb l
    (show Continuous (fun x => x * (x + t) - 2 * r) by fun_prop)
  refine ((hd.div_const q).fun_add (((hasDerivAt_intervalA_tilt hb l).fun_pow 2).const_mul r)).congr_deriv ?_
  unfold r at he
  rw [he]
  unfold f g q r
  rw [intervalIntegral.integral_const_mul (2 * tiltMean t 0 (fun y => y ^ 2) * intervalA t b l)]
  ring

end GaussianOrthoplex
