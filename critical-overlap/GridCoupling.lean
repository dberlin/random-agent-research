module
public import MaskChannel
public import SurvivalScale
public import KmtCompare

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset PaperLib.Probability.Concentration
open scoped Topology Classical

/-- At least one prefix discrepancy exceeds the coupling radius. -/
def offGrid (n : ℕ) (r : ℝ) :=
  {z : (Fin n → ℝ) × (Fin n → ℝ) | ∃ j : Fin (n+1),
    r < |prefixSum n j.val z.1 - prefixSum n j.val z.2|}

lemma measurableSet_offGrid (n : ℕ) (r : ℝ) : MeasurableSet (offGrid n r) := by
  simp only [offGrid, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (((measurable_prefixSum n j.val).comp measurable_fst).sub
        ((measurable_prefixSum n j.val).comp measurable_snd)))

/-- Couple the standardized scores to Gaussian increments with a logarithmic
prefix discrepancy outside an event of quadratically decaying probability. -/
theorem Walk.grid_coupling {α : Type} [Fintype α] (p : Walk α) :
    ∃ D K : ℝ, 0 < D ∧ 0 < K ∧ ∀ n : ℕ, 0 < n →
      ∃ μ : Measure ((Fin n → ℝ) × (Fin n → ℝ)), IsProbabilityMeasure μ ∧
        MeasurePreserving Prod.fst μ (p.scores n) ∧
        MeasurePreserving Prod.snd μ (stdGaussPi n) ∧
        μ.real (offGrid n (D * logLength n)) ≤ K / (n+1:ℝ)^2 := by
  obtain ⟨hb, hm, hv⟩ := p.scoreLaw_standard
  obtain ⟨lam, K, A, hlam, hK, hc⟩ := grid_coupling_compare p.scoreLaw hb hm hv
  let D := ((A : ℝ) + 2) / lam
  refine ⟨D, K, by unfold D; positivity, zero_lt_one.trans_le hK, fun n hn => ?_⟩
  obtain ⟨μ, hμ, hfst, hsnd, hcmp⟩ := hc n hn
  refine ⟨μ, hμ, hfst, hsnd, ?_⟩
  have h := hcmp (D * logLength n) (measurableSet_offGrid n (D * logLength n))
    MeasurableSet.empty fun _ ⟨j, hj⟩ hclose => (hj.not_ge (hclose j)).elim
  rw [measureReal_empty, zero_add] at h
  exact h.trans (coupling_tail hlam hK A n)

end
end CriticalOverlap
