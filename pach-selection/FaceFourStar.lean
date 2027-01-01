module

public import FaceStarWitness
public import FaceFourUniform

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Finset Orthant

theorem four_from_star {n : ℕ} (T : FacetSimplex n) (hN : 26 ≤ n+2) (hne : ¬T.Regular)
    (grid : Star.Mesh) (hstar : T.LargeStar) :
    ∃ I : Finset (Fin (n+2)), I.card = 4 ∧ T.internalAngle I < regularAngle I := by
  by_cases hno : ∀ I : Finset (Fin (n+2)), I.card = 4 → regularAngle I ≤ T.weights.angle I
  · exact T.four_of_max_edge hN hne (T.max_of_star hN grid hstar (T.uniform_extension (by omega)) hno).le
  push Not at hno
  obtain ⟨I,hI,hi⟩ := hno
  exact ⟨I,hI,(T.internalAngle_eq I).trans_lt hi⟩

end PachSelection.FacetSimplex
