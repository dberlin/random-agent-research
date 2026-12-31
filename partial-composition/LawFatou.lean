module

public import ProductLawConverse

@[expose] public section
noncomputable section
namespace PartialComposition.ProductLaw.Cosine
open MeasureTheory Filter Topology
open scoped ENNReal

/-- Nonnegative approximants with an eventual common integral bound.
    In particular, finiteness of the limiting moment is a conclusion. -/
lemma pass {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (hi : ∀ n, Integrable (F n)) (hn : ∀ n x, 0 ≤ F n x)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hb : ∀ᶠ n in atTop, (∫ x, F n x) ≤ C) : Integrable f ∧ (∫ x, f x) ≤ C := by
  have bound : liminf (fun n => ∫⁻ x, ‖F n x‖ₑ) atTop ≤ ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    apply Eventually.frequently
    filter_upwards [hb] with n h
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.norm_of_nonneg (hn n _)] using h
  have point : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := ae_of_all _ hl
  have pos (x) : 0 ≤ f x := ge_of_tendsto (hl x) (Eventually.of_forall fun n => hn n x)
  have hf := integrable_of_tendsto point (fun n => (hi n).aestronglyMeasurable)
    (bound.trans_lt ENNReal.ofReal_lt_top).ne
  have h := (lintegral_eNorm_le_liminf_of_tendsto point
    (fun n => (hi n).aemeasurable.eNorm)).trans bound
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hf,ENNReal.ofReal_le_ofReal_iff hc] at h
  refine ⟨hf,?_⟩
  simpa only [Real.norm_of_nonneg (pos _)] using h

end PartialComposition.ProductLaw.Cosine
