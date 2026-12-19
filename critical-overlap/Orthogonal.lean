module
public import LogBlock
public import BlendMotion
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology Classical

private lemma cut_law {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Trace} (hm : Measurable X) (hX : IsPreBrownianReal (fun t x => X x t) μ)
    (d : ℝ≥0) : MeasurePreserving (cut d ∘ X) μ (reference d) := by
  have hc : MeasurePreserving (cut d) wiener (reference d) := ⟨measurable_cut d, rfl⟩
  refine hc.comp ⟨hm, Measure.eq_of_forall_finset_subset_dense_map_evalFinset_eq dense_univ
    fun I _ => ?_⟩
  rw [wiener, Measure.map_map (ContinuousMap.measurable_evalFinset I) hm,
    Measure.map_map (ContinuousMap.measurable_evalFinset I) measurable_samplePath]
  simp only [Function.comp_def, ContinuousMap.evalFinset_def]
  exact (hX.hasLaw I).map_eq.trans (isPreBrownianReal_gluedWienerProcess.hasLaw I).map_eq.symm

private lemma rotated_indep (a b : ℝ) :
    IndepFun (fun z t => blend a b t z) (fun z t => blend (-b) a t z) (WP.prod WP) := by
  let X (t : ℝ≥0) (z : WienerSample × WienerSample) := W t z.1
  let Y (t : ℝ≥0) (z : WienerSample × WienerSample) := W t z.2
  have hw : IsPreBrownianReal W WP := isPreBrownianReal_gluedWienerProcess
  have hx : IsPreBrownianReal X (WP.prod WP) :=
    ⟨fun I => (hw.hasLaw I).comp measurePreserving_fst.hasLaw⟩
  have hy : IsPreBrownianReal Y (WP.prod WP) :=
    ⟨fun I => (hw.hasLaw I).comp measurePreserving_snd.hasLaw⟩
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero ?_
    (fun s => (measurable_blend a b s).aemeasurable)
    (fun t => (measurable_blend (-b) a t).aemeasurable) (fun s t => ?_)
  · -- Index the two rows together, scaling each independent column before adding.
    let time : ℝ≥0 ⊕ ℝ≥0 → ℝ≥0 := Sum.elim id id
    let u : ℝ≥0 ⊕ ℝ≥0 → ℝ := Sum.elim (fun _ => a) (fun _ => -b)
    let v : ℝ≥0 ⊕ ℝ≥0 → ℝ := Sum.elim (fun _ => b) (fun _ => a)
    have hg : IsGaussianProcess (fun i z => u i • X (time i) z + v i • Y (time i) z)
        (WP.prod WP) := by
      refine ⟨fun I => ?_⟩
      have hw' := hw.isGaussianProcess.comp_right time
      exact iIndepFun.hasGaussianLaw_fun_add
        (((hx.isGaussianProcess.comp_right time).smul u).hasGaussianLaw I)
        (((hy.isGaussianProcess.comp_right time).smul v).hasGaussianLaw I)
        (indepFun_prod₀ ((hw'.smul u).hasGaussianLaw I).aemeasurable
          ((hw'.smul v).hasGaussianLaw I).aemeasurable)
    exact hg.congr fun i => by cases i <;> exact EventuallyEq.rfl
  · have mx t := (hx.hasLaw_eval t).hasGaussianLaw.memLp_two
    have my t := (hy.hasLaw_eval t).hasGaussianLaw.memLp_two
    have cross (u v : ℝ≥0) : cov[X u, Y v; WP.prod WP] = 0 :=
      (indepFun_prod₀ (hw.aemeasurable u) (hw.aemeasurable v)).covariance_eq_zero (mx u) (my v)
    change cov[a • X s + b • Y s, (-b) • X t + a • Y t; WP.prod WP] = 0
    rw [covariance_add_left ((mx s).const_smul a) ((my s).const_smul b)
        (((mx t).const_smul (-b)).add ((my t).const_smul a)),
      covariance_add_right ((mx s).const_smul a) ((mx t).const_smul (-b)) ((my t).const_smul a),
      covariance_add_right ((my s).const_smul b) ((mx t).const_smul (-b)) ((my t).const_smul a)]
    simp only [covariance_smul_left, covariance_smul_right, hx.covariance_eval,
      hy.covariance_eval, covariance_comm (Y s) (X t), cross]
    ring

/-- Rotating two independent stopped Wiener paths preserves their product law. -/
theorem orthogonal {a b : ℝ} (hab : a^2+b^2=1) (d : ℝ≥0) :
    MeasurePreserving (fun z => (combine a b z, combine (-b) a z))
      ((reference d).prod (reference d)) ((reference d).prod (reference d)) := by
  let F (u v : ℝ) (z : WienerSample × WienerSample) : Trace :=
    ⟨fun t => blend u v t z, continuous_blend u v z⟩
  have law {u v : ℝ} (h : u^2 + v^2 = 1) := cut_law (X := F u v)
    (ContinuousMap.measurable_iff_eval.mpr (measurable_blend u v)) (blend_motion h) d
  have h₁ := law hab
  have h₂ := law (u := -b) (v := a) (by rw [neg_sq, add_comm, hab])
  have hle (u v : ℝ) : MeasurableSpace.comap (cut d ∘ F u v) inferInstance ≤
      MeasurableSpace.pi.comap (fun z t => blend u v t z) := by
    let : MeasurableSpace (WienerSample × WienerSample) :=
      MeasurableSpace.pi.comap (fun z t => blend u v t z)
    exact measurable_iff_comap_le.mp (ContinuousMap.measurable_iff_eval.mpr fun t =>
      (comap_measurable (fun z t => blend u v t z)).eval (a := min d t))
  have hi : IndepFun (cut d ∘ F a b) (cut d ∘ F (-b) a) (WP.prod WP) :=
    indep_of_indep_of_le (rotated_indep a b) (hle a b) (hle (-b) a)
  have hp := cut_law measurable_samplePath isPreBrownianReal_gluedWienerProcess d
  have hm := (measurable_combine a b).prodMk (measurable_combine (-b) a)
  refine ⟨hm, ?_⟩
  conv_lhs => rw [← (hp.prod hp).map_eq, Measure.map_map hm (hp.prod hp).measurable]
  exact (hi.map_prod_eq_prod_map_map h₁.measurable.aemeasurable h₂.measurable.aemeasurable).trans
    (by rw [h₁.map_eq, h₂.map_eq])

theorem neg_preserving (d : ℝ≥0) :
    MeasurePreserving (fun x : Trace => -x) (reference d) (reference d) := by
  have hm : Measurable (fun x : Trace => -x) := measurable_id.neg
  have hp := cut_law measurable_samplePath isPreBrownianReal_gluedWienerProcess d
  refine ⟨hm, ?_⟩
  conv_lhs => rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  exact (cut_law (hm.comp measurable_samplePath) isPreBrownianReal_gluedWienerProcess.neg d).map_eq

end
end CriticalOverlap
