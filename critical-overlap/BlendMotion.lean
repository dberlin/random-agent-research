module
public import WienerChannel
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology Classical

/-- A normalized linear combination of the two independent Wiener paths is Brownian. -/
theorem blend_motion {a b : ℝ} (hab : a^2 + b^2 = 1) :
    IsPreBrownianReal (blend a b) (WP.prod WP) := by
  let X (t : ℝ≥0) (z : WienerSample × WienerSample) := W t z.1
  let Y (t : ℝ≥0) (z : WienerSample × WienerSample) := W t z.2
  have hw : IsPreBrownianReal W WP := isPreBrownianReal_gluedWienerProcess
  have hx : IsPreBrownianReal X (WP.prod WP) :=
    ⟨fun I => (hw.hasLaw I).comp measurePreserving_fst.hasLaw⟩
  have hy : IsPreBrownianReal Y (WP.prod WP) :=
    ⟨fun I => (hw.hasLaw I).comp measurePreserving_snd.hasLaw⟩
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ?_⟩ (fun t => ?_)
    (fun s t hst => ?_)
  · have hg := hw.isGaussianProcess.hasGaussianLaw I
    exact iIndepFun.hasGaussianLaw_fun_add
      ((hx.isGaussianProcess.hasGaussianLaw I).fun_smul a)
      ((hy.isGaussianProcess.hasGaussianLaw I).fun_smul b)
      (indepFun_prod₀ (hg.fun_smul a).aemeasurable (hg.fun_smul b).aemeasurable)
  · change (∫ z, a * X t z + b * Y t z ∂WP.prod WP) = 0
    rw [integral_add ((hx.integrable_eval t).const_mul a) ((hy.integrable_eval t).const_mul b),
      integral_const_mul, integral_const_mul, hx.integral_eval, hy.integral_eval]
    simp
  · have mx t := (hx.hasLaw_eval t).hasGaussianLaw.memLp_two
    have my t := (hy.hasLaw_eval t).hasGaussianLaw.memLp_two
    have cross (u v : ℝ≥0) : cov[X u, Y v; WP.prod WP] = 0 :=
      (indepFun_prod₀ (hw.aemeasurable u) (hw.aemeasurable v)).covariance_eq_zero (mx u) (my v)
    change cov[a • X s + b • Y s, a • X t + b • Y t; WP.prod WP] = s
    rw [covariance_add_left ((mx s).const_smul a) ((my s).const_smul b)
        (((mx t).const_smul a).add ((my t).const_smul b)),
      covariance_add_right ((mx s).const_smul a) ((mx t).const_smul a) ((my t).const_smul b),
      covariance_add_right ((my s).const_smul b) ((mx t).const_smul a) ((my t).const_smul b)]
    simp only [covariance_smul_left, covariance_smul_right, hx.covariance_eval,
      hy.covariance_eval, min_eq_left hst, covariance_comm (Y s) (X t), cross]
    linear_combination (s : ℝ) * hab

end
end CriticalOverlap
