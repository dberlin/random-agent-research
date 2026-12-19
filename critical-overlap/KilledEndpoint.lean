module
public import HitReflection
public import RadialWindow

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

private lemma reflected_density_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    gaussianPDF (-x) 1 y + ENNReal.ofReal (dirichletHalfLineKernel 1 x y) =
      gaussianPDF x 1 y := by
  unfold gaussianPDF
  rw [← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _)
    (dirichletHalfLineKernel_nonneg 1 hx.le hy.le)]
  rw [dirichletHalfLineKernel_def, heatKernel1D_sub_comm]
  simp only [heatKernel1D_of_pos (zero_lt_one : (0 : ℝ) < 1), gaussianPDFReal_def,
    NNReal.coe_one, sub_neg_eq_add, add_comm y x, add_sub_cancel]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- Split on first passage before cancelling the reflected mass. Cancellation
is only used on measurable sets, where both Gaussian measures are finite. -/
private lemma killed_endpoint_map (hw : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (X · ω)) (h0 : ∀ ω, X 0 ω = 0) {x : ℝ} (hx : 0 < x) :
    (P.restrict {ω | processRunningMax X 1 ω ≤ x}).map (fun ω => x - X 1 ω) =
      (volume.restrict (Set.Ioi 0)).withDensity
        (fun y => ENNReal.ofReal (dirichletHalfLineKernel 1 x y)) := by
  let H := {ω | x ≤ processRunningMax X 1 ω}
  have hH : MeasurableSet H := measurableSet_le measurable_const (measurable_processRunningMax hm hc 1)
  have hmax : ∀ ω, X 1 ω ≤ processRunningMax X 1 ω := fun ω =>
    le_processRunningMax_of_mem_Icc (hc ω) ⟨bot_le, le_rfl⟩
  have hnull : P {ω | processRunningMax X 1 ω = x} = 0 := by
    have hf := hw.isFilteredPreBrownianReal_natural fun t => (hm t).stronglyMeasurable
    have hl := hf.hasLaw_processRunningMax_foldedNormalMeasure hc h0 (zero_lt_one : (0 : ℝ≥0) < 1)
    rw [hl.measure_eq (p := fun y => y = x) (measurableSet_singleton x),
      TauCeti.Probability.foldedNormalMeasure_eq_withDensity]
    exact measure_singleton _
  have hclear : {ω | processRunningMax X 1 ω ≤ x} =ᵐ[P] Hᶜ := by
    have hn : ∀ᵐ ω ∂P, processRunningMax X 1 ω ≠ x := by
      rw [ae_iff]; simpa using hnull
    filter_upwards [hn] with ω hω
    exact ⟨fun h => not_le.mpr (lt_of_le_of_ne h hω), fun h => (lt_of_not_ge h).le⟩
  rw [Measure.restrict_congr_set hclear]
  have hp : HasLaw (fun ω => x - X 1 ω) (gaussianReal x 1) P := by
    simpa using gaussianReal_const_sub (hw.hasLaw_eval 1) x
  have hn : HasLaw (fun ω => X 1 ω - x) (gaussianReal (-x) 1) P := by
    simpa using gaussianReal_sub_const (hw.hasLaw_eval 1) x
  ext s hs
  let A := s ∩ Set.Ioi (0 : ℝ)
  have hA : MeasurableSet A := hs.inter measurableSet_Ioi
  let f : ℝ → ℝ≥0∞ := A.indicator 1
  have hfm : Measurable f := measurable_one.indicator hA
  have hhit : (∫⁻ ω in H, f (x - X 1 ω) ∂P) = gaussianReal (-x) 1 A := by
    rw [hit_reflection hw hm hc h0 hx 1 f hfm]
    have hzero : (∫⁻ ω in Hᶜ, f (X 1 ω - x) ∂P) = 0 := by
      refine (setLIntegral_congr_fun hH.compl (g := fun _ => 0) fun ω hω => ?_).trans lintegral_zero
      exact Set.indicator_of_notMem (show X 1 ω - x ∉ A from
        fun h => hω ((sub_pos.mp h.2).le.trans (hmax ω))) _
    exact (add_zero _).symm.trans <| (congrArg (_ + ·) hzero.symm).trans <|
      (lintegral_add_compl _ hH).trans <| (hn.lintegral_comp hfm.aemeasurable).trans
        (lintegral_indicator_one hA)
  have hsurvive : (∫⁻ ω in Hᶜ, f (x - X 1 ω) ∂P) =
      ((P.restrict Hᶜ).map (fun ω => x - X 1 ω)) s := by
    rw [← lintegral_indicator_one hs, lintegral_map (g := fun ω => x - X 1 ω)
      (measurable_one.indicator hs) (measurable_const.sub (hm 1))]
    refine setLIntegral_congr_fun hH.compl fun ω hω => ?_
    have hy : 0 < x - X 1 ω := sub_pos.mpr ((hmax ω).trans_lt (lt_of_not_ge hω))
    simp [f, A, Set.indicator, hy]
  rw [withDensity_apply _ hs, Measure.restrict_restrict hs]
  apply (ENNReal.add_right_inj (measure_ne_top (gaussianReal (-x) 1) A)).mp
  calc
    _ = gaussianReal x 1 A := by
      rw [← hhit, ← hsurvive, lintegral_add_compl _ hH, hp.lintegral_comp hfm.aemeasurable]
      exact lintegral_indicator_one hA
    _ = _ := by
      rw [gaussianReal_apply _ one_ne_zero, gaussianReal_apply _ one_ne_zero,
        ← lintegral_add_left (measurable_gaussianPDF _ _)]
      exact setLIntegral_congr_fun hA fun y hy => (reflected_density_add hx hy.2).symm

theorem killed_endpoint (hw : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (hc : ∀ ω, Continuous (X · ω)) (h0 : ∀ ω, X 0 ω = 0) {x : ℝ} (hx : 0 < x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω in {ω | processRunningMax X 1 ω ≤ x}, g (x - X 1 ω) ∂P) =
      ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (dirichletHalfLineKernel 1 x y) * g y := by
  have hd : Measurable (fun y => ENNReal.ofReal (dirichletHalfLineKernel 1 x y)) := by
    simp only [dirichletHalfLineKernel_def, heatKernel1D_of_pos (zero_lt_one : (0 : ℝ) < 1)]
    fun_prop
  rw [← lintegral_map (g := fun ω => x - X 1 ω) hg (measurable_const.sub (hm 1)),
    killed_endpoint_map hw hm hc h0 hx,
    lintegral_withDensity_eq_lintegral_mul _ hd hg]
  rfl

end
end CriticalOverlap
