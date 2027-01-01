module

public import FaceExplicitRanges
public import FaceFourFinal

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real
variable {n q : ℕ} (T : FacetSimplex n)

/-- The four explicit alternatives use `n+2` facet labels in this development. -/
def ExplicitRange (q : ℕ) :=
  (q = 4 ∧ 26 ≤ n+2) ∨ T.weights.PositiveRows q ∨ T.weights.GramRestricted q ∨
    ((∀ i j, i ≠ j → T.dihedral i j ≤ π/2) ∧
      (4000*q^2 ≤ n+1 ∨ 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ (n:ℝ)+2-q))

theorem explicit_minimum (hq : 4 ≤ q) (hqn : q ≤ n) (hr : T.ExplicitRange q) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  rcases hr with ⟨rfl,h⟩|h|h|⟨hd,h⟩
  · exact T.four_minimum h
  · exact T.positive_row_minimum hq hqn h
  · exact T.gram_restricted_minimum hq hqn h
  exact T.nonobtuse_explicit_minimum hq hqn hd h

theorem explicit_face_angles (hq : 4 ≤ q) (hqn : q ≤ n) (hr : T.ExplicitRange q) :
    ∃ r, IsLeast (T.faceAngles q) r ∧ r ≤ benchmark hqn ∧ (r = benchmark hqn ↔ T.Regular) :=
  ⟨T.minimumAngle hqn,T.minimum_isLeast hqn,T.explicit_minimum hq hqn hr⟩

theorem explicit_vertices (hq : 4 ≤ q) (hqn : q ≤ n)
    {v : Fin (n+2) → Fin (n+1) → ℝ} (hv : AffineIndependent ℝ v) :
    ∃! T : FacetSimplex n, T.v = v ∧ (T.ExplicitRange q → ∃ r, IsLeast (T.faceAngles q) r ∧
      r ≤ benchmark hqn ∧ (r = benchmark hqn ↔ ∃ d : ℝ, 0 < d ∧ ∀ i j, i ≠ j →
        (v i-v j) ⬝ᵥ (v i-v j) = d)) := by
  obtain ⟨U,hu⟩ := of_vertices hv
  refine ⟨U,⟨hu,fun h => ?_⟩,?_⟩
  · rw [← hu]
    exact U.explicit_face_angles hq hqn h
  intro V hv'
  exact (vertices_bijective n).1 (Subtype.ext (hv'.1.trans hu.symm))

end PachSelection.FacetSimplex
