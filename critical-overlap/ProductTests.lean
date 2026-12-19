module
public import LogBlock
public import Mathlib.Probability.Independence.Integration

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

def testOK {X : Type} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ) : Prop :=
  Measurable g ∧ (∃ C, ∀ x, |g x| ≤ C) ∧ (∫ x, exp (g x) ∂μ) ≤ 1

def condOK {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure Y)
    (g : X × Y → ℝ) : Prop :=
  Measurable g ∧ (∃ C, ∀ z, |g z| ≤ C) ∧ ∀ x, (∫ y, exp (g (x,y)) ∂ν) ≤ 1

private lemma exp_sum_le_one {k : ℕ} {d : ℝ≥0} (X : Fin k → WienerSample → Trace)
    (hX : ∀ i, MeasurePreserving (X i) WP (reference d)) (hi : iIndepFun X WP)
    (f : Fin k → Trace → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i, (∫ t, exp (f i t) ∂reference d) ≤ 1) :
    (∫ x, exp (∑ i, f i (X i x)) ∂WP) ≤ 1 := by
  simp only [Real.exp_sum]
  rw [hi.integral_fun_prod_comp (f := fun i t => exp (f i t))
    (fun i => (hX i).measurable.aemeasurable) (fun i => (hf i).exp.aestronglyMeasurable)]
  refine Finset.prod_le_one₀ (fun _ _ => integral_nonneg fun _ => (exp_pos _).le) ?_
  intro i _
  rw [← integral_map (hX i).measurable.aemeasurable (hf i).exp.aestronglyMeasurable,
    (hX i).map_eq]
  exact hb i

theorem test_product {k : ℕ} {d : ℝ≥0} (X : Fin k → WienerSample → Trace)
    (hX : ∀ i, MeasurePreserving (X i) WP (reference d)) (hi : iIndepFun X WP)
    (g : Trace → ℝ) (h : testOK (reference d) g) : testOK WP (fun x => ∑ i, g (X i x)) := by
  obtain ⟨hg, ⟨C, hC⟩, hb⟩ := h
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => hg.comp (hX i).measurable),
    ⟨∑ _ : Fin k, C, fun x => ?_⟩, exp_sum_le_one X hX hi (fun _ => g) (fun _ => hg) (fun _ => hb)⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hC _)

theorem cond_product {k : ℕ} {d : ℝ≥0} (X : Fin k → WienerSample → Trace)
    (hX : ∀ i, MeasurePreserving (X i) WP (reference d)) (hi : iIndepFun X WP)
    (g : Trace × Trace → ℝ) (h : condOK (X := Trace) (reference d) g) :
    condOK (X := WienerSample) WP (fun z => ∑ i, g (X i z.1,X i z.2)) := by
  obtain ⟨hg, ⟨C, hC⟩, hb⟩ := h
  refine ⟨Finset.measurable_fun_sum _ (fun i _ => hg.comp
    (((hX i).measurable.comp measurable_fst).prodMk ((hX i).measurable.comp measurable_snd))),
    ⟨∑ _ : Fin k, C, fun z => ?_⟩, fun x => ?_⟩
  · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hC _)
  · exact exp_sum_le_one X hX hi (fun i y => g (X i x,y))
      (fun _ => hg.comp (measurable_const.prodMk measurable_id)) (fun i => hb (X i x))

end
end CriticalOverlap
