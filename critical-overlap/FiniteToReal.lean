module
public import IncrementEntropy

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

lemma finiteWeight_nn (a b : ℝ) (d : ℝ≥0) {x : ℝ} (v : ℝ) {p : ℝ}
    (hx : 0 < x) (hp : 0 < p) : ∀ᵐ z ∂windowBase d, 0 ≤ finiteWeight a b d x v p z := by
  have h : ∀ᵐ z ∂windowBase d, z.1 ∈ Set.Ioi (0 : ℝ) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h] with z hz
  unfold finiteWeight
  by_cases hc : z ∈ clear a b d
  · rw [Set.indicator_of_mem hc]
    exact div_nonneg (mul_nonneg (dirichletHalfLineKernel_nonneg 1 hx.le (le_of_lt hz))
      measureReal_nonneg) hp.le
  · rw [Set.indicator_of_notMem hc]

lemma measurable_finiteWeight (a b : ℝ) (d : ℝ≥0) (x v p : ℝ) :
    Measurable (finiteWeight a b d x v p) := by
  have mono : Monotone normalBand := fun _ _ h =>
    measureReal_mono (fun _ hz => le_trans hz h)
  unfold finiteWeight
  refine Measurable.indicator ?_ (measurableSet_clear _ _ _)
  refine (Measurable.mul ?_ (mono.measurable.comp ((measurable_gap a b d).mul_const v))).div_const p
  simp only [dirichletHalfLineKernel_def, heatKernel1D_of_pos one_pos]
  fun_prop

theorem real_observation {a b σ : ℝ} {n : ℕ} {s d : ℝ≥0} {x v : ℝ} (hx : 0 < x)
    (hp : 0 < (WP.prod WP).real (survivor a b σ n))
    (he : ∀ f : Trace × Trace → ℝ≥0∞, Measurable f →
      (∫⁻ z in survivor a b σ n, f (draw s d z.1, draw s d z.2) ∂WP.prod WP) =
        ENNReal.ofReal ((WP.prod WP).real (survivor a b σ n)) *
          ∫⁻ z, ENNReal.ofReal (finiteWeight a b d x v ((WP.prod WP).real (survivor a b σ n)) z) *
            f z.2 ∂windowBase d) :
    let q := finiteWeight a b d x v ((WP.prod WP).real (survivor a b σ n))
    Integrable q (windowBase d) ∧ (∫ z, q z ∂windowBase d) = 1 ∧
      ∀ f : Trace × Trace → ℝ, Measurable f → (∃ C, ∀ z, |f z| ≤ C) →
        observedMean a b σ n s d f = ∫ z, q z * f z.2 ∂windowBase d := by
  intro q
  have hn : 0 ≤ᵐ[windowBase d] q := finiteWeight_nn a b d v hx hp
  have hm : Measurable q := measurable_finiteWeight a b d x v _
  have part (g : Trace × Trace → ℝ) (hg : Measurable g) :
      (∫⁻ z in survivor a b σ n, ENNReal.ofReal (g (draw s d z.1, draw s d z.2))
        ∂WP.prod WP).toReal / (WP.prod WP).real (survivor a b σ n) =
      (∫⁻ z, ENNReal.ofReal (q z * g z.2) ∂windowBase d).toReal := by
    rw [he _ hg.ennreal_ofReal, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le,
      mul_div_cancel_left₀ _ hp.ne']
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hn] with z hz
    exact (ENNReal.ofReal_mul hz).symm
  have mass : (∫ z, q z ∂windowBase d) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
    simpa [measureReal_def, div_self (show ((WP.prod WP) (survivor a b σ n)).toReal ≠ 0 from hp.ne')]
      using (part (fun _ => 1) measurable_const).symm
  have hi : Integrable q (windowBase d) := by
    by_contra h
    exact one_ne_zero (mass.symm.trans (integral_undef h))
  refine ⟨hi, mass, ?_⟩
  rintro f hf ⟨C, hC⟩
  have hl : Integrable (fun z => f (draw s d z.1, draw s d z.2))
      ((WP.prod WP).restrict (survivor a b σ n)) := by
    refine (integrable_const C).mono' (hf.comp (((measurable_draw s d).comp measurable_fst).prodMk
      ((measurable_draw s d).comp measurable_snd))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC _
  have hr : Integrable (fun z => q z * f z.2) (windowBase d) :=
    hi.mul_bdd (c := C) (hf.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC _)
  rw [observedMean, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hl,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hr, sub_div, part f hf]
  simp only [← mul_neg]
  exact congrArg (_ - ·) (part (fun z => -f z) hf.neg)

end
end CriticalOverlap
