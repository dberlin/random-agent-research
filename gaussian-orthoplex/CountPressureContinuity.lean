module

public import Mathlib

@[expose] public section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m
local notation "Z" => (I → E) × ℝ

private theorem stable_membership (z : Z) (x : E) (hx : ∀ i, ⟪z.1 i, x⟫ ≠ z.2) :
    ∀ᶠ w in 𝓝 z, (∀ i, ⟪w.1 i, x⟫ ≤ w.2) ↔ (∀ i, ⟪z.1 i, x⟫ ≤ z.2) := by
  have hc (i : I) : Continuous (fun w : Z => ⟪w.1 i, x⟫) := by fun_prop
  by_cases h : ∀ i, ⟪z.1 i, x⟫ ≤ z.2
  · have he : ∀ᶠ w in 𝓝 z, ∀ i, ⟪w.1 i, x⟫ < w.2 := by
      refine eventually_all.mpr fun i => ?_
      exact (isOpen_lt (hc i) continuous_snd).mem_nhds ((h i).lt_of_ne (hx i))
    exact he.mono fun _ hw => iff_of_true (fun i => (hw i).le) h
  · obtain ⟨i, hi⟩ := not_forall.mp h
    have he : ∀ᶠ w in 𝓝 z, w.2 < ⟪w.1 i, x⟫ :=
      (isOpen_lt continuous_snd (hc i)).mem_nhds (lt_of_not_ge hi)
    exact he.mono fun _ hw => iff_of_false (fun h' => hw.not_ge (h' i)) h

/-- Joint continuity at all tuples whose defining hyperplanes are null. -/
theorem pressure_probability_continuousAt (μ : Measure E) [IsFiniteMeasure μ]
    (z : Z) (hnull : ∀ i, μ {x | ⟪z.1 i, x⟫ = z.2} = 0) :
    ContinuousAt (fun w : Z => μ.real {x | ∀ i, ⟪w.1 i, x⟫ ≤ w.2}) z := by
  let A (w : Z) := {x | ∀ i, ⟪w.1 i, x⟫ ≤ w.2}
  let f (w : Z) := (A w).indicator (1 : E → ℝ)
  have hA (w : Z) : MeasurableSet (A w) := by
    unfold A
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  have hf (w : Z) : (∫ x, f w x ∂μ) = μ.real (A w) := integral_indicator_one (hA w)
  suffices h : Tendsto (fun w => ∫ x, f w x ∂μ) (𝓝 z) (𝓝 (∫ x, f z x ∂μ)) by
    simp only [hf] at h
    exact h
  refine tendsto_integral_filter_of_dominated_convergence (F := f) (f := f z) (fun _ => 1)
    (Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_) (integrable_const _) ?_
  · exact (measurable_const.indicator (hA w)).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ A w
    · simp [f, hx]
    · simp [f, hx]
  · have ha : ∀ᵐ x ∂μ, ∀ i, ⟪z.1 i, x⟫ ≠ z.2 := by
      refine ae_all_iff.mpr fun i => ae_iff.mpr ?_
      simpa only [ne_eq, not_not] using hnull i
    filter_upwards [ha] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [stable_membership z x hx] with w hw
    have hmem : x ∈ A w ↔ x ∈ A z := hw
    by_cases h : x ∈ A z
    · unfold f
      rw [Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h)]
    · unfold f
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hmem.mp h)]

theorem pressure_probability_continuousOn (μ : Measure E) [IsFiniteMeasure μ]
    (hnull : ∀ v : E, ‖v‖ = 1 → ∀ t : ℝ, 0 < t → μ {x | ⟪v, x⟫ = t} = 0) :
    ContinuousOn (fun z : Z => μ.real {x | ∀ i, ⟪z.1 i, x⟫ ≤ z.2})
      ({u : I → E | ∀ i, ‖u i‖ = 1} ×ˢ Ioi 0) := by
  intro z hz
  exact (pressure_probability_continuousAt μ z (fun i => hnull _ (hz.1 i) _ hz.2)).continuousWithinAt

end GaussianOrthoplex.Count
