module

public import FacetSection

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count
noncomputable section

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

def facetSection (u : I → E) (t : ℝ) (i : I) (s : ℝ) : ℝ :=
  (stdGaussian E).real {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x s⟫ ≤ t}

def polyMass (u : I → E) (t : ℝ) : ℝ :=
  (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t}

theorem measurable_facets (u : I → E) (a : I → ℝ) :
    MeasurableSet {x | ∀ i, ⟪u i, x⟫ ≤ a i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem measurable_others (u : I → E) (a : I → ℝ) (i : I) :
    MeasurableSet {x | ∀ j, j ≠ i → ⟪u j, x⟫ ≤ a j} := by
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet

end
end GaussianOrthoplex.Count
