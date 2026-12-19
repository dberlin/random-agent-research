module
public import IncrementEntropy
public import TauCeti.InformationTheory.KullbackLeibler.Variational

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology Classical

theorem normalized_KL {X : Type} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hb : BddAbove {z : ℝ | ∃ f : X → ℝ, testOK ν f ∧ z = ∫ x, f x ∂μ}) :
    InformationTheory.klDiv μ ν = ENNReal.ofReal
      (sSup {z : ℝ | ∃ f : X → ℝ, testOK ν f ∧ z = ∫ x, f x ∂μ}) := by
  have upper : InformationTheory.klDiv μ ν ≤ ENNReal.ofReal
      (sSup {z : ℝ | ∃ f : X → ℝ, testOK ν f ∧ z = ∫ x, f x ∂μ}) := by
    rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
    refine iSup₂_le fun f hf => iSup_le fun ⟨C, hC⟩ => ENNReal.ofReal_le_ofReal
      (le_csSup hb ?_)
    let Z := ∫ x, exp (f x) ∂ν
    refine ⟨fun x => f x - log Z, ⟨hf.sub measurable_const,
      ⟨C + |log Z|, fun x => (abs_sub _ _).trans (add_le_add_left (hC x) _)⟩, ?_⟩, ?_⟩
    · simp_rw [exp_sub]
      rw [integral_div, div_le_iff₀ (exp_pos _), one_mul]
      exact le_exp_log _
    · have hi : Integrable f μ := .of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
      rw [integral_sub hi (integrable_const _)]
      simp [Z]
  have ht := ne_of_lt (lt_of_le_of_lt upper ENNReal.ofReal_lt_top)
  refine le_antisymm upper ((ENNReal.ofReal_le_iff_le_toReal ht).2 (csSup_le ?_ ?_))
  · exact ⟨_, fun _ => 0, ⟨measurable_const, ⟨0, by simp⟩, by simp⟩, rfl⟩
  · rintro _ ⟨f, ⟨hf, hC, he⟩, rfl⟩
    apply (ENNReal.ofReal_le_iff_le_toReal ht).1
    rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
    refine le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hC
      (ENNReal.ofReal_le_ofReal ?_)))
    rw [le_sub_iff_add_le]
    exact add_le_of_nonpos_right (Real.log_nonpos (integral_nonneg fun _ => (exp_pos _).le) he)

end
end CriticalOverlap
