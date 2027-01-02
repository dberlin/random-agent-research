module

public import FanMass
public import HullSupport

@[expose] public section

namespace SphericalCovering

open Module
open scoped RealInnerProductSpace

variable {E I ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Any ray used with a positive coefficient is common to both chambers. -/
def FanFaceToFace (B : I → Basis (Fin n) ℝ E) : Prop :=
  ∀ c d x, (∀ i, 0 ≤ (B c).equivFun x i) → (∀ j, 0 ≤ (B d).equivFun x j) →
    ∀ i, 0 < (B c).equivFun x i → ∃ j, B d j = B c i

/-- A triangulation subordinate to the exposed faces of the original site hull.
The normal is scaled to give height one; repetitions of the input sites are allowed. -/
structure SupportedFan (v : ι → E) (B : I → Basis (Fin n) ℝ E) : Prop where
  fan : IsCompleteFan B
  faces : FanFaceToFace B
  sites : ∀ c i, B c i ∈ Set.range v
  supporting : ∀ c, ∃ y : E, (∀ i, ⟪y, v i⟫ ≤ 1) ∧ ∀ j, ⟪y, B c j⟫ = 1

end SphericalCovering
