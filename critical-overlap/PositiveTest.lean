module
public import VariationalKL
public import WindowLaw

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology Classical

theorem positive_test {a b : ℝ} (hab : a^2+b^2=1) {d : ℝ≥0} (hd : 0 < d) (t : ℝ)
    (hne : (radialLaw a b d).real {z | t < z.2.2 d} < (reference d).real {v | t < v d}) :
    ∃ g : Trace × Trace → ℝ, condOK (X := Trace) (reference d) g ∧ 0 < blockMean a b d g := by
  let p : ℝ × Trace × Trace → Trace := fun z => z.2.2
  have hp : Measurable p := measurable_snd.snd
  let μ := (radialLaw a b d).map p
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hp.aemeasurable).mpr (radial_probability hab hd)
  by_contra h
  have hub : 0 ∈ upperBounds {z : ℝ | ∃ f : Trace → ℝ, testOK (reference d) f ∧
      z = ∫ v, f v ∂μ} := by
    rintro _ ⟨f, ⟨hf, ⟨C, hC⟩, he⟩, rfl⟩
    refine le_of_not_gt fun hpos => h ⟨fun z => f z.2,
      ⟨hf.comp measurable_snd, ⟨C, fun z => hC z.2⟩, fun _ => he⟩, ?_⟩
    rw [blockMean_integral]
    unfold μ at hpos
    rw [integral_map hp.aemeasurable hf.aestronglyMeasurable] at hpos
    exact hpos
  have heq : μ = reference d := by
    rw [← InformationTheory.klDiv_eq_zero_iff, normalized_KL μ (reference d) ⟨0, hub⟩]
    exact ENNReal.ofReal_eq_zero.mpr (csSup_le
      ⟨_, fun _ => 0, ⟨measurable_const, ⟨0, by simp⟩, by simp⟩, rfl⟩ hub)
  have hs : MeasurableSet {v : Trace | t < v d} :=
    measurableSet_lt measurable_const (continuous_eval_const d).measurable
  apply hne.ne
  rw [← heq, measureReal_def, measureReal_def]
  unfold μ
  rw [Measure.map_apply hp hs]
  rfl

end
end CriticalOverlap
