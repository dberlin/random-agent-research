module

public import Mathlib

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem isCompact_unit_tuples (d : ℕ) :
    IsCompact {u : Fin (2 * d) → EuclideanSpace ℝ (Fin d) | ∀ i, ‖u i‖ = 1} := by
  simpa only [Metric.mem_sphere, dist_zero_right] using
    (isCompact_pi_infinite fun _ : Fin (2 * d) =>
      isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1)

private theorem norm_ball_subset {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) :
    {x : E | ‖x‖ < t} ⊆ {x | ∀ i, ⟪u i, x⟫ ≤ t} := by
  intro x hx i
  calc
    ⟪u i, x⟫ ≤ ‖u i‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ t := by rw [hu, one_mul]; exact le_of_lt hx

theorem pressure_probability_pos (μ : Measure E) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t) :
    0 < μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} := by
  have ho : IsOpen {x : E | ‖x‖ < t} := isOpen_lt continuous_norm continuous_const
  have hp := ho.measure_pos μ ⟨0, show ‖(0 : E)‖ < t by rwa [norm_zero]⟩
  exact (ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)).trans_le
    (measureReal_mono (norm_ball_subset hu t))

/-- Tightness at infinity here needs no Gaussian estimate: all tuples contain the same ball. -/
theorem pressure_uniform_tail (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ) (ha : a < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ u : I → E, (∀ i, ‖u i‖ = 1) → a < μ.real {x | ∀ i, ⟪u i, x⟫ ≤ t} := by
  let B (t : ℝ) := {x : E | ‖x‖ < t}
  have hm : Monotone B := fun _ _ h _ hx => lt_of_lt_of_le hx h
  have he : (⋃ t, B t) = univ := by
    exact eq_univ_of_forall fun x => mem_iUnion.mpr
      ⟨‖x‖ + 1, show ‖x‖ < ‖x‖ + 1 by linarith⟩
  have h := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [he, measure_univ] at h
  have hr : Tendsto (fun t => μ.real (B t)) atTop (𝓝 1) := by
    simpa only [ENNReal.toReal_one, Function.comp_def, measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  filter_upwards [hr.eventually (lt_mem_nhds ha)] with t ht u hu
  exact ht.trans_le (measureReal_mono (norm_ball_subset hu t))

end GaussianOrthoplex
