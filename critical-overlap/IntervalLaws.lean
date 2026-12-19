module
public import RadialMoment
public import KilledEndpoint

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

lemma band_variance {t : ℝ≥0} (ht : 0 < t) (h : ℝ) :
    (gaussianReal 0 t).real {z : ℝ | |z| ≤ h} = normalBand (h / √(t:ℝ)) := by
  have hs : 0 < √(t:ℝ) := by positivity
  have hv : NNReal.mk ((√(t:ℝ)) ^ 2) (sq_nonneg _) = t := by ext; simp
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(t:ℝ))
  rw [mul_zero, mul_one, hv] at hm
  rw [← hm, normalBand, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  have he : (√(t:ℝ) * ·) ⁻¹' {z : ℝ | |z| ≤ h} = {z : ℝ | |z| ≤ h / √(t:ℝ)} := by
    ext z
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,abs_mul,abs_of_pos hs,le_div_iff₀ hs,mul_comm (√(t:ℝ))]
  rw [he]

lemma ref_preserving (d : ℝ≥0) :
    MeasurePreserving (cut d ∘ samplePath) WP (reference d) :=
  (show MeasurePreserving (cut d) wiener (reference d) from ⟨measurable_cut d,rfl⟩).comp path_preserving

lemma reference_max {a b : ℝ} (hab : a^2+b^2=1) {d : ℝ≥0} (hd : 0 < d) (x : ℝ) :
    ((reference d).prod (reference d)).real {z | ceiling d (combine a b z) ≤ x} =
      normalBand (x / √(d:ℝ)) := by
  let T := cut d ∘ samplePath
  have hp := (ref_preserving d).prod (ref_preserving d)
  have hA : MeasurableSet {z | ceiling d (combine a b z) ≤ x} :=
    measurableSet_le ((measurable_ceiling d).comp (measurable_combine a b)) measurable_const
  have he := hp.measure_preimage hA.nullMeasurableSet
  have hs : Prod.map T T ⁻¹' {z | ceiling d (combine a b z) ≤ x} = pathEvent a b d x := by
    ext ⟨u,v⟩
    exact (congrArg (· ≤ x) (ceiling_combine_cut a b d u v)).to_iff
  unfold T at hs
  rw [Measure.real,← he,hs]
  exact (reflected_barrier (blend_motion hab) (fun t => (measurable_blend _ _ t).stronglyMeasurable)
    (continuous_blend a b) (blend_zero a b) hd x).trans (band_variance hd x)

lemma late_mass {a b : ℝ} (hab : a^2+b^2=1) {d : ℝ≥0} (hd : 0 < d) (x : ℝ) :
    (wiener.prod wiener) {z | ceiling d (combine a b z) ≤ x} =
      ENNReal.ofReal (normalBand (x / √(d:ℝ))) := by
  have hp := path_preserving.prod path_preserving
  have hA : MeasurableSet {z | ceiling d (combine a b z) ≤ x} :=
    measurableSet_le ((measurable_ceiling d).comp (measurable_combine a b)) measurable_const
  have he := hp.measure_preimage hA.nullMeasurableSet
  have hr := (reflected_barrier (blend_motion hab) (fun t => (measurable_blend _ _ t).stronglyMeasurable)
    (continuous_blend a b) (blend_zero a b) hd x).trans (band_variance hd x)
  rw [← hr,ofReal_measureReal,← he]
  rfl

lemma entrance_law {a b : ℝ} (hab : a^2+b^2=1) {x : ℝ} (hx : 0 < x)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in {z | ceiling 1 (combine a b z) ≤ x}, g (x - combine a b z 1)
      ∂(reference 1).prod (reference 1)) =
      ∫⁻ y in Set.Ioi 0, ENNReal.ofReal (dirichletHalfLineKernel 1 x y) * g y := by
  let T := cut 1 ∘ samplePath
  have hp := (ref_preserving 1).prod (ref_preserving 1)
  have hA : MeasurableSet {z | ceiling 1 (combine a b z) ≤ x} :=
    measurableSet_le ((measurable_ceiling _).comp (measurable_combine _ _)) measurable_const
  have hf : Measurable (fun z => g (x - combine a b z 1)) :=
    hg.comp (measurable_const.sub ((continuous_eval_const _).measurable.comp (measurable_combine _ _)))
  rw [← lintegral_indicator hA, ← hp.map_eq, lintegral_map (hf.indicator hA) hp.measurable,
    ← killed_endpoint (blend_motion hab) (measurable_blend _ _) (continuous_blend _ _) (blend_zero _ _) hx g hg,
    ← lintegral_indicator (show MeasurableSet {ω | processRunningMax (blend a b) 1 ω ≤ x}
      from measurableSet_pathEvent a b 1 x)]
  apply lintegral_congr
  rintro ⟨u,v⟩
  have he : combine a b (T u,T v) 1 = blend a b 1 (u,v) := by simp [T,cut,samplePath,combine,blend]
  have hmax : ceiling 1 (combine a b (T u,T v)) = processRunningMax (blend a b) 1 (u,v) :=
    ceiling_combine_cut _ _ _ _ _
  simp only [Set.indicator,Set.mem_ofPred_eq]
  change (if ceiling 1 (combine a b (T u,T v)) ≤ x then g (x - combine a b (T u,T v) 1) else 0) = _
  rw [hmax,he]

end
end CriticalOverlap
