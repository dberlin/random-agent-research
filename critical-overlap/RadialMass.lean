module
public import RadialWindow

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

def maxwell : Measure ℝ := (volume.restrict (Set.Ioi 0)).withDensity
  (fun x => ENNReal.ofReal (2*x^2*heatKernel1D 1 x))

instance : IsProbabilityMeasure maxwell where
  measure_univ := by
    rw [maxwell, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    refine Eq.trans ?_ (setLIntegral_Ioi_bessel3DTransitionDensity one_pos (le_refl 0))
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [bessel3DTransitionDensity_zero_left one_pos hx, div_one]

lemma radial_nn (a b : ℝ) (d : ℝ≥0) : ∀ᵐ z ∂windowBase d, 0 ≤ radialWeight a b d z := by
  have h : ∀ᵐ z ∂windowBase d, z.1 ∈ Set.Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h] with z hz
  unfold radialWeight
  by_cases hc : z ∈ clear a b d
  · rw [Set.indicator_of_mem hc]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hz))
      (heatKernel1D_nonneg _ _)) (gap_nonneg hc)
  · rw [Set.indicator_of_notMem hc]

theorem radial_marginal {a b : ℝ} {d : ℝ≥0}
    (hm : ∀ x : ℝ, 0 < x → (∫⁻ z, ENNReal.ofReal
      (({z : Trace × Trace | ceiling d (combine a b z) ≤ x} : Set _).indicator
        (fun y => x - combine a b y d) z) ∂(reference d).prod (reference d)) = ENNReal.ofReal x)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal (radialWeight a b d z) * f z.1 ∂windowBase d) =
      ∫⁻ x in Set.Ioi 0, ENNReal.ofReal (2*x^2*heatKernel1D 1 x) * f x := by
  unfold windowBase
  rw [lintegral_prod (fun z : WindowSample => ENNReal.ofReal (radialWeight a b d z) * f z.1)
    (((measurable_radialWeight a b d).ennreal_ofReal.mul (hf.comp measurable_fst)).aemeasurable)]
  dsimp only
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 ≤ 2*x*heatKernel1D 1 x :=
    mul_nonneg (mul_nonneg zero_le_two (le_of_lt hx)) (heatKernel1D_nonneg _ _)
  have hmeas : Measurable (fun z : Trace × Trace => ENNReal.ofReal (radialWeight a b d (x,z))) :=
    ((measurable_radialWeight a b d).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [lintegral_mul_const _ hmeas,
    show 2*x^2*heatKernel1D 1 x = 2*x*heatKernel1D 1 x * x by ring,
    ENNReal.ofReal_mul hp, ← hm x hx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_mul hp]
  by_cases hc : ceiling d (combine a b z) ≤ x <;>
    simp [radialWeight, clear, Set.indicator, hc, gap]

end
end CriticalOverlap
