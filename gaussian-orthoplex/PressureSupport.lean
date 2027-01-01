module

public import Mathlib

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- Extending the ray through the opposite facet center strictly beyond the threshold
is possible unless that opposite normal occurs. -/
theorem missing_antipode_witness {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    {t : ℝ} (ht : 0 < t) (i : I) (ha : ¬∃ j, u j = -u i) :
    ∃ x : E, (∀ j, ⟪u j, x⟫ < t) ∧ ⟪u i, x⟫ < -t := by
  have h (j : I) : -1 < ⟪u j, u i⟫ := by
    refine lt_of_le_of_ne (neg_one_le_real_inner_of_norm_eq_one (hu j) (hu i)) fun he => ?_
    exact ha ⟨j, (inner_eq_neg_one_iff_of_norm_eq_one (hu j) (hu i)).mp he.symm⟩
  have he : ∀ᶠ s in 𝓝[>] t, ∀ j, (-s) * ⟪u j, u i⟫ < t := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun s : ℝ => (-s) * ⟪u j, u i⟫) := by fun_prop
    have hlt : (-t) * ⟪u j, u i⟫ < t := by linarith only [mul_lt_mul_of_pos_left (h j) ht]
    exact mem_nhdsWithin_of_mem_nhds ((isOpen_lt hc continuous_const).mem_nhds hlt)
  obtain ⟨s, hs, hle⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨(-s) • u i, fun j => ?_, ?_⟩
  · rw [real_inner_smul_right]
    exact hle j
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    exact neg_lt_neg hs

theorem missing_antipode_positive (μ : Measure E) [Measure.IsOpenPosMeasure μ]
    {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t) (i : I)
    (ha : ¬∃ j, u j = -u i) :
    0 < μ {x | (∀ j, ⟪u j, x⟫ ≤ t) ∧ ⟪u i, x⟫ < -t} := by
  have ho : IsOpen {x : E | ∀ j, ⟪u j, x⟫ < t} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hi : IsOpen {x : E | ⟪u i, x⟫ < -t} :=
    isOpen_lt (continuous_const.inner continuous_id) continuous_const
  obtain ⟨x, hx, hxi⟩ := missing_antipode_witness hu ht i ha
  refine ((ho.inter hi).measure_pos μ ⟨x, hx, hxi⟩).trans_le (measure_mono ?_)
  exact fun _ hy => ⟨fun j => (hy.1 j).le, hy.2⟩

theorem antipode_of_support (μ : Measure E) [Measure.IsOpenPosMeasure μ]
    {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t) (i : I)
    (hs : ∀ᵐ x ∂μ, (∀ j, ⟪u j, x⟫ ≤ t) → -t ≤ ⟪u i, x⟫) : ∃ j, u j = -u i := by
  by_contra ha
  apply (missing_antipode_positive μ hu ht i ha).ne'
  refine measure_mono_null ?_ (ae_iff.mp hs)
  intro x hx himp
  exact hx.2.not_ge (himp hx.1)

end GaussianOrthoplex
