module

public import PachConstant

/-! Passing a probability law to the positive-mass cells of a finite measurable grid. -/

@[expose] public section
namespace PachSelection
open MeasureTheory Finset

/-- Dropping null fibers preserves total mass. Every selection in the resulting
    finite law lifts to the union of the corresponding original fibers. -/
theorem exists_image_law {k : ℕ} (μ : Measure (PachPoint k)) [IsProbabilityMeasure μ]
    (q : PachPoint k → PachPoint k) (hq : Measurable q) (hf : (Set.range q).Finite) :
    ∃ (S : Finset (PachPoint k)) (p : ↥S → ℝ), (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
      ∀ T : Finset ↥S, ENNReal.ofReal (∑ j ∈ T, p j) = μ (q ⁻¹' (Subtype.val '' (T : Set ↥S))) := by
  classical
  let w (y : PachPoint k) := μ.real (q ⁻¹' {y})
  let S := hf.toFinset.filter (fun y => 0 < w y)
  have hsum (s : Finset (PachPoint k)) : ∑ y ∈ s, w y = μ.real (q ⁻¹' (s : Set _)) :=
    sum_measureReal_preimage_singleton s (fun y _ => hq (measurableSet_singleton y))
  refine ⟨S, fun j => w j, fun j => (mem_filter.mp j.property).2, ?_, fun T => ?_⟩
  · rw [sum_coe_sort]
    calc
      _ = ∑ y ∈ hf.toFinset, w y := by
        apply sum_subset (filter_subset _ _)
        intro y hy hnot
        exact le_antisymm (not_lt.mp (fun h => hnot (mem_filter.mpr ⟨hy,h⟩))) measureReal_nonneg
      _ = 1 := by rw [hsum, Set.Finite.coe_toFinset, Set.preimage_range, probReal_univ]
  · rw [← sum_image (f := w) (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h),
      hsum, coe_image, ofReal_measureReal]

end PachSelection
