module
public import BesselIncrements
public import Orthogonal
public import VariationalKL

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter InformationTheory
open scoped NNReal ENNReal Topology Classical

lemma bessel_probability {d : ℝ≥0} (hd : 0 < d) : IsProbabilityMeasure (besselWindow d) := by
  have ht := rotated_window (orthogonal (a := 1) (b := 0) (by norm_num) d)
  have := radial_probability (a := 1) (b := 0) (by norm_num) hd
  have he := ht.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  rw [Set.preimage_univ,measure_univ,← Set.univ_prod_univ,Measure.prod_prod,
    measure_univ (μ := reference d),mul_one] at he
  exact ⟨he.symm⟩

lemma variance_weights {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) : (√ρ)^2 + (√(1-ρ))^2 = 1 := by
  rw [sq_sqrt hρ.1.le,sq_sqrt (sub_nonneg.mpr hρ.2.le)]; ring

/-- Orthogonal rotation changes to the gap and independent-noise basis.
The first path is the negative of the mixed increment, including its sign. -/
lemma mixed_preserving {ρ u : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u) :
    MeasurePreserving (fun z : WindowSample => -z.2.1)
      (radialLaw (√ρ) (√(1-ρ)) (duration u)) (mixedIncrements ρ u) := by
  let d := duration u
  let a := √ρ
  let b := √(1-ρ)
  have hab : a^2+b^2=1 := variance_weights hρ
  have := bessel_probability (duration_pos hu)
  have hg : MeasurePreserving (fun z : ℝ × Trace => -z.2) (besselWindow d) (besselIncrements d) :=
    ⟨measurable_snd.neg,rfl⟩
  have ht := (hg.prod (MeasurePreserving.id (reference d))).comp (rotated_window (orthogonal hab d))
  have hm : MeasurePreserving (combine a b) ((besselIncrements d).prod (reference d))
      (mixedIncrements ρ u) := ⟨measurable_combine _ _,rfl⟩
  convert hm.comp ht using 1
  funext z
  ext t
  change -(z.2.1 t) = a * -(a*z.2.1 t + b*z.2.2 t) + b * (-b*z.2.1 t + a*z.2.2 t)
  linear_combination z.2.1 t * hab

private lemma neg_test {d : ℝ≥0} {f : Trace → ℝ} (h : testOK (reference d) f) :
    testOK (reference d) (fun x => f (-x)) := by
  obtain ⟨hm,⟨C,hC⟩,he⟩ := h
  refine ⟨hm.comp measurable_neg,⟨C,fun _ => hC _⟩,?_⟩
  have heq := integral_map (μ := reference d) (neg_preserving d).measurable.aemeasurable
    hm.exp.aestronglyMeasurable
  rw [(neg_preserving d).map_eq] at heq
  exact heq.symm.le.trans he

lemma mixed_tests {ρ u : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u) :
    windowTests (√ρ) (√(1-ρ)) (duration u) =
    {z | ∃ f : Trace → ℝ, testOK (reference (duration u)) f ∧ z = ∫ x, f x ∂mixedIncrements ρ u} := by
  have hm := mixed_preserving hρ hu
  have he (f : Trace → ℝ) (hf : Measurable f) :
      (∫ x, f x ∂mixedIncrements ρ u) =
        blockMean (√ρ) (√(1-ρ)) (duration u) (fun z => f (-z.1)) := by
    rw [blockMean_integral,← hm.map_eq,integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable]
  ext z
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨_,neg_test hf,?_⟩
    rw [he _ (neg_test hf).1]
    simp
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,neg_test hf,he f hf.1⟩

/-- The actual KL divergence of the increment process, not just a lower
bound from observing finitely many coordinates. -/
theorem mixed_entropy {ρ u : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hu : 0 < u)
    (hb : BddAbove (windowTests (√ρ) (√(1-ρ)) (duration u))) :
    klDiv (mixedIncrements ρ u) (reference (duration u)) = ENNReal.ofReal (incrementEntropy ρ u) ∧
    (klDiv (mixedIncrements ρ u) (reference (duration u))).toReal = incrementEntropy ρ u := by
  have h := mixed_preserving hρ hu
  have := radial_probability (variance_weights hρ) (duration_pos hu)
  have : IsProbabilityMeasure (mixedIncrements ρ u) :=
    ⟨(h.measure_preimage MeasurableSet.univ.nullMeasurableSet).symm.trans measure_univ⟩
  have hz : 0 ∈ windowTests (√ρ) (√(1-ρ)) (duration u) :=
    ⟨fun _ => 0,⟨measurable_const,⟨0,by simp⟩,by simp⟩,by simp [blockMean]⟩
  have hn : 0 ≤ incrementEntropy ρ u := le_csSup hb hz
  rw [mixed_tests hρ hu] at hb
  have he := normalized_KL _ _ hb
  rw [← mixed_tests hρ hu] at he
  exact ⟨he,by rw [he]; exact ENNReal.toReal_ofReal hn⟩

end
end CriticalOverlap
