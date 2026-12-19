module
public import GaussianTransfer
public import ConditioningRate
public import VarianceSplit
public import BlendMotion
public import ChannelIdentity
public import ChannelGrid

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

/-- Density of the first Brownian motion under joint survival of the blend,
relative to its unconditioned law. -/
def survivingDensity (a b : ℝ) (t : ℝ≥0) (h : ℝ) (x : WienerSample) :=
  chance WP (pathEvent a b t h) x / (WP.prod WP).real (pathEvent a b t h)

def survivorEntropy (ρ σ : ℝ) (n : ℕ) :=
  densityEntropy WP (survivingDensity (√ρ) (√(1-ρ)) n (logLength n ^ 2 / σ))

lemma path_cost_rate {ρ σ r : ℝ} (hσ : 0 < σ)
    (hw : IsPreBrownianReal (blend (√ρ) (√(1-ρ))) (WP.prod WP))
    (hr : Tendsto (fun n => survivorEntropy ρ σ n / logLength n) atTop (𝓝 r)) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
      pathCost (√ρ) (√(1-ρ)) n (logLength n ^ 2 / σ) / logLength n) atTop
      (𝓝 (√(2/π)/σ*(1/2-r))) := by
  let E := fun n : ℕ => pathEvent (√ρ) (√(1-ρ)) n (logLength n ^ 2 / σ)
  let q := fun n => (WP.prod WP).real (E n)
  have hq : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 * q n) atTop (𝓝 (√(2/π)/σ)) := by
    simpa only [zero_mul,add_zero] using path_survival hw hσ 0
  have hc : 0 < √(2/π)/σ := by positivity
  have ht := hq.mul ((conditioning_rate q hc hq).sub hr)
  refine ht.congr' ?_
  filter_upwards [hq.eventually_const_lt hc] with n hn
  have hp := pos_of_mul_pos_right hn (by positivity)
  have he := channel_identity WP WP (show MeasurableSet (E n) from measurableSet_pathEvent _ _ _ _) hp
  change channelCost WP WP (E n) / q n = -log (q n) - survivorEntropy ρ σ n at he
  rw [← sub_div, ← he, ← mul_div_assoc, mul_assoc, mul_div_cancel₀ _ hp.ne']
  rfl

namespace CriticalSource
variable (s : CriticalSource)

/-- Reduction of both optimal asymptotics to one entropy limit for two
independent Brownian motions. No discrete limit is assumed. -/
theorem optima_of_survivor_entropy (ha : 1/2 < s.a) {r : ℝ}
    (hr : Tendsto (fun n => survivorEntropy s.rho s.walk.sigma n / logLength n) atTop (𝓝 r)) :
    Tendsto (fun n => (peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n)) /
      logLength n) atTop (𝓝 (1/2-r)) ∧
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n * bestOverlap (s.law n) (s.mask n))
      atTop (𝓝 (√(2 / π) / s.walk.sigma * (1/2-r))) := by
  have hw := blend_motion (s.blend_variance ha)
  rw [s.mask_weight,s.input_weight ha] at hw
  have ht := (path_sampling hw s.walk.sigma_pos).add (path_cost_rate s.walk.sigma_pos hw hr)
  rw [zero_add] at ht
  apply s.optima_of_gaussian_cost ha
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [s.gaussianCost_eq ha, s.mask_weight, s.input_weight ha, ← add_div, ← mul_add, sub_add_cancel]

end CriticalSource
end
end CriticalOverlap
