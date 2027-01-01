module

public import FacetSection

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

def volumeSectionSet (u : I → E) (R : ℝ) (i : I) (s : ℝ) : Set E :=
  {x | ⟪u i, x⟫ ∈ Icc (0 : ℝ) 1 ∧ ‖slicePoint (u i) x s‖ ≤ R ∧
    ∀ j, j ≠ i → ⟪u j, slicePoint (u i) x s⟫ ≤ 1}

noncomputable def volumeSection (u : I → E) (R : ℝ) (i : I) (s : ℝ) : ℝ :=
  volume.real (volumeSectionSet u R i s)

end GaussianOrthoplex.Count
