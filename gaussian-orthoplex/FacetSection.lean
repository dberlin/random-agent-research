module

public import Mathlib

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex
noncomputable section

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def slicePoint (v x : E) (s : ℝ) : E := x - ⟪v, x⟫ • v + s • v

def facetSection (u : I → E) (t : ℝ) (i : I) (s : ℝ) : ℝ :=
  (stdGaussian E).real {x | ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x s⟫ ≤ t}

def polyMass (u : I → E) (t : ℝ) : ℝ :=
  (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t}

theorem slicePoint_projection {v : E} (hv : ‖v‖ = 1) (x : E) (s : ℝ) :
    ⟪v, slicePoint v x s⟫ = s := by
  simp [slicePoint, inner_add_right, inner_sub_right, real_inner_smul_right, hv]

theorem slicePoint_inner (v w x : E) (s : ℝ) :
    ⟪w, slicePoint v x s⟫ = ⟪w - ⟪w, v⟫ • v, x⟫ + s * ⟪w, v⟫ := by
  rw [slicePoint, inner_add_right, inner_sub_right, inner_sub_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  ring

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
end GaussianOrthoplex
