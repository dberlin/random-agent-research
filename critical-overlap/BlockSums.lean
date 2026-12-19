module
public import IncrementEntropy
public import BlockEntropy
public import DrawIndependent
public import ContinuousRate

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

private lemma sum_observedMean {a b σ : ℝ} {n k : ℕ} (s : Fin k → ℝ≥0) (d : ℝ≥0)
    (f : Trace × Trace → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ z, |f z| ≤ C) :
    (∑ i, observedMean a b σ n (s i) d f) =
      (∫ z in survivor a b σ n, ∑ i, f (draw (s i) d z.1, draw (s i) d z.2) ∂WP.prod WP) /
        (WP.prod WP).real (survivor a b σ n) := by
  obtain ⟨C, hC⟩ := hb
  let g := fun (i : Fin k) (z : WienerSample × WienerSample) =>
    f (draw (s i) d z.1, draw (s i) d z.2)
  have hi (i : Fin k) : IntegrableOn (g i) (survivor a b σ n) (WP.prod WP) := by
    have hm := measurable_draw (s i) d
    have hg : Measurable (g i) := hf.comp ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))
    apply (integrable_const C).mono' hg.aestronglyMeasurable
    exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC _
  rw [integral_finsetSum _ (f := g) (fun i _ => hi i), Finset.sum_div]
  rfl

theorem first_sum {ρ σ : ℝ} (n : ℕ)
    (hp : 0 < (WP.prod WP).real (survivor (√ρ) (√(1-ρ)) σ n))
    {k : ℕ} (s : Fin k → ℝ≥0) (d : ℝ≥0) (hs : ∀ i, 0 < s i)
    (hsep : ∀ i j, i < j → s i + s i * d ≤ s j)
    (f : Trace → ℝ) (hf : testOK (reference d) f) :
    (∑ i, observedMean (√ρ) (√(1-ρ)) σ n (s i) d (fun z => f z.1)) ≤ survivorEntropy ρ σ n := by
  obtain ⟨C, hC⟩ := hf.2.1
  rw [sum_observedMean s d (fun z => f z.1) (hf.1.comp measurable_fst) ⟨C, fun z => hC z.1⟩]
  have ht := test_product _ (fun i => draw_preserving (hs i) d) (draw_independent s d hs hsep) f hf
  have he : MeasurableSet (survivor (√ρ) (√(1-ρ)) σ n) := measurableSet_pathEvent _ _ _ _
  exact first_test WP WP he hp _ ht.1 ht.2.1 ht.2.2

theorem second_sum {ρ σ : ℝ} (n : ℕ)
    (hp : 0 < (WP.prod WP).real (survivor (√ρ) (√(1-ρ)) σ n))
    {k : ℕ} (s : Fin k → ℝ≥0) (d : ℝ≥0) (hs : ∀ i, 0 < s i)
    (hsep : ∀ i j, i < j → s i + s i * d ≤ s j)
    (f : Trace × Trace → ℝ) (hf : condOK (X := Trace) (reference d) f) :
    (∑ i, observedMean (√ρ) (√(1-ρ)) σ n (s i) d f) ≤
      -log ((WP.prod WP).real (survivor (√ρ) (√(1-ρ)) σ n)) - survivorEntropy ρ σ n := by
  rw [sum_observedMean s d f hf.1 hf.2.1]
  have ht := cond_product _ (fun i => draw_preserving (hs i) d) (draw_independent s d hs hsep) f hf
  have he : MeasurableSet (survivor (√ρ) (√(1-ρ)) σ n) := measurableSet_pathEvent _ _ _ _
  exact (conditional_test WP WP he hp _ ht.1 ht.2.1 ht.2.2).trans_eq (channel_identity WP WP he hp)

end
end CriticalOverlap
