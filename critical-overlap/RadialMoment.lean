module
public import RadialWindow
public import BlendMotion

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

lemma ceiling_combine_cut (a b : ℝ) (d : ℝ≥0) (x y : WienerSample) :
    ceiling d (combine a b (cut d (samplePath x), cut d (samplePath y))) =
      processRunningMax (blend a b) d (x,y) := by
  apply eq_of_forall_ge_iff
  intro r
  unfold ceiling
  rw [processRunningMax_le_iff (X := fun t (z : Trace) => z t)
    (combine a b (cut d (samplePath x), cut d (samplePath y))).continuous,
    processRunningMax_le_iff (continuous_blend a b (x,y))]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  change blend a b (min d t) (x,y) ≤ r ↔ blend a b t (x,y) ≤ r
  rw [min_eq_right ht.2]

lemma blend_max_ne_ae {a b : ℝ} (hab : a^2+b^2=1) {d : ℝ≥0} (hd : 0 < d)
    {x : ℝ} (hx : 0 < x) :
    ∀ᵐ z ∂WP.prod WP, processRunningMax (blend a b) d z ≠ x := by
  have hw := blend_motion hab
  have hf := hw.isFilteredPreBrownianReal_natural (fun t => (measurable_blend a b t).stronglyMeasurable)
  have hr := hf.hasLaw_processRunningMax_foldedNormalMeasure (continuous_blend a b) (blend_zero a b) hd
  have he := hw.hasLaw_eval d
  have ha := he.abs_gaussianReal_foldedNormalMeasure hd.ne'
  have hs := measurableSet_singleton x
  have hh := ((hr.measure_eq hs).trans (ha.measure_eq hs).symm).trans
    (he.measure_eq (hs.preimage continuous_abs.measurable))
  have : NullSingletonClass (gaussianReal 0 d) := nullSingletonClass_gaussianReal hd.ne'
  rw [ae_iff]
  simp only [not_ne_iff]
  refine hh.trans (measure_mono_null ?_ (measure_union_null (measure_singleton x) (measure_singleton (-x))))
  intro y hy
  exact (abs_eq hx.le).mp hy

/-- Reflection cancels the signed gap on paths that have hit the barrier. -/
theorem gap_moment {a b : ℝ} (hab : a^2+b^2=1) (d : ℝ≥0) (hd : 0 < d) (x : ℝ) (hx : 0 < x)
    (hsym : ∀ (g : ℝ → ℝ≥0∞), Measurable g →
      (∫⁻ z in {z | x ≤ processRunningMax (blend a b) d z}, g (x - blend a b d z) ∂WP.prod WP) =
      ∫⁻ z in {z | x ≤ processRunningMax (blend a b) d z}, g (blend a b d z - x) ∂WP.prod WP) :
    (∫⁻ z, ENNReal.ofReal (({z : Trace × Trace | ceiling d (combine a b z) ≤ x} : Set _).indicator
      (fun y => x - combine a b y d) z) ∂(reference d).prod (reference d)) = ENNReal.ofReal x := by
  let H := {z | x ≤ processRunningMax (blend a b) d z}
  let f := fun z => x - blend a b d z
  have hm : MeasurableSet H := measurableSet_le measurable_const
    (measurable_processRunningMax (measurable_blend a b) (continuous_blend a b) d)
  have hw := blend_motion hab
  have hi : Integrable f (WP.prod WP) := (integrable_const x).sub (hw.integrable_eval d)
  have hhit : (∫ z in H, f z ∂WP.prod WP) = 0 := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi.integrableOn]
    simp only [f, neg_sub, H, hsym ENNReal.ofReal ENNReal.measurable_ofReal, sub_self]
  have hmean := integral_add_compl hm hi
  rw [hhit, zero_add] at hmean
  have hfull : (∫ z, f z ∂WP.prod WP) = x := by
    dsimp [f]
    rw [integral_sub (integrable_const x) (hw.integrable_eval d), hw.integral_eval]
    simp
  have hnonneg : 0 ≤ᵐ[WP.prod WP] Hᶜ.indicator f := by
    refine ae_of_all _ fun z => Set.indicator_nonneg (fun y hy => ?_) z
    exact sub_nonneg.mpr ((le_processRunningMax_of_mem_Icc (continuous_blend a b y)
      ⟨bot_le, le_rfl⟩).trans (le_of_not_ge hy))
  have hcut : MeasurePreserving (cut d ∘ samplePath) WP (reference d) :=
    (show MeasurePreserving (cut d) wiener (reference d) from ⟨measurable_cut d,rfl⟩).comp path_preserving
  have hmeas : Measurable (({z : Trace × Trace | ceiling d (combine a b z) ≤ x} : Set _).indicator
      (fun y => x - combine a b y d)) :=
    (measurable_const.sub ((continuous_eval_const d).measurable.comp (measurable_combine a b))).indicator
      (measurableSet_le ((measurable_ceiling d).comp (measurable_combine a b)) measurable_const)
  rw [← (hcut.prod hcut).lintegral_comp hmeas.ennreal_ofReal]
  calc
    _ = ∫⁻ z, ENNReal.ofReal (Hᶜ.indicator f z) ∂WP.prod WP := by
      apply lintegral_congr_ae
      filter_upwards [blend_max_ne_ae hab hd hx] with z hz
      let u := (cut d (samplePath z.1), cut d (samplePath z.2))
      have hu : ceiling d (combine a b u) = processRunningMax (blend a b) d z :=
        ceiling_combine_cut a b d z.1 z.2
      have he : combine a b u d = blend a b d z := by
        change blend a b (min d d) z = _
        rw [min_self]
      change ENNReal.ofReal (({v | ceiling d (combine a b v) ≤ x} : Set _).indicator
        (fun y => x - combine a b y d) u) = _
      simp only [Set.indicator, Set.mem_ofPred_eq, hu, he, Set.mem_compl_iff, H, f, not_le,
        lt_iff_le_and_ne, hz, ne_eq, not_false_eq_true, and_true]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi.indicator hm.compl) hnonneg,
        integral_indicator hm.compl, hmean, hfull]

end
end CriticalOverlap
