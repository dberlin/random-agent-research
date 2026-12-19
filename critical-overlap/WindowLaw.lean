module
public import RadialMoment
public import RadialMass
public import HitReflection
public import IncrementEntropy

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

/-- The three-dimensional Bessel window, expressed in the two independent
noise coordinates used to observe the walk. -/
def radialLaw (a b : ℝ) (d : ℝ≥0) :=
  (windowBase d).withDensity (fun z => ENNReal.ofReal (radialWeight a b d z))

theorem maxwell_marginal {a b : ℝ} (hab : a^2+b^2=1) {d : ℝ≥0} (hd : 0 < d) :
    MeasurePreserving Prod.fst (radialLaw a b d) maxwell := by
  refine ⟨measurable_fst,?_⟩
  ext s hs
  rw [Measure.map_apply measurable_fst hs,radialLaw,withDensity_apply _ (measurable_fst hs),
    maxwell,withDensity_apply _ hs]
  have hm := fun x hx => gap_moment hab d hd x hx
    (hit_reflection (blend_motion hab) (measurable_blend a b) (continuous_blend a b)
      (blend_zero a b) hx d)
  have he := radial_marginal hm (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  rw [← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs]
  simpa only [Set.indicator,Set.mem_preimage,mul_ite,mul_one,mul_zero] using he

theorem radial_probability {a b : ℝ} (hab : a^2+b^2=1) {d : ℝ≥0} (hd : 0 < d) :
    IsProbabilityMeasure (radialLaw a b d) := by
  have hp := maxwell_marginal hab hd
  exact ⟨(hp.measure_preimage MeasurableSet.univ.nullMeasurableSet).trans measure_univ⟩

theorem radial_density {a b : ℝ} (hab : a^2+b^2=1) {d : ℝ≥0} (hd : 0 < d) :
    Integrable (radialWeight a b d) (windowBase d) ∧
    (∫ z, radialWeight a b d z ∂windowBase d) = 1 := by
  have h := (radial_probability hab hd).measure_univ
  rw [radialLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
  constructor
  · refine ⟨(measurable_radialWeight a b d).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    apply lt_of_eq_of_lt _ (by rw [h]; exact ENNReal.one_lt_top :
      (∫⁻ z, ENNReal.ofReal (radialWeight a b d z) ∂windowBase d) < ⊤)
    apply lintegral_congr_ae
    filter_upwards [radial_nn a b d] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg hz]
  · rw [integral_eq_lintegral_of_nonneg_ae (radial_nn a b d)
      (measurable_radialWeight a b d).aestronglyMeasurable,h,ENNReal.toReal_one]

lemma radial_clear (a b : ℝ) (d : ℝ≥0) : ∀ᵐ z ∂radialLaw a b d, z ∈ clear a b d := by
  unfold radialLaw
  refine (ae_withDensity_iff (measurable_radialWeight a b d).ennreal_ofReal).mpr ?_
  exact Eventually.of_forall fun z hn => by
    by_contra h
    simp [radialWeight, h] at hn

lemma blockMean_integral (a b : ℝ) (d : ℝ≥0) (f : Trace × Trace → ℝ) :
    blockMean a b d f = ∫ z, f z.2 ∂radialLaw a b d := by
  rw [radialLaw,integral_withDensity_eq_integral_toReal_smul
    (measurable_radialWeight a b d).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [radial_nn a b d] with z hz
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

end
end CriticalOverlap
