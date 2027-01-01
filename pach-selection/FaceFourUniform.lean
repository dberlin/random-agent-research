module

public import FaceCutUniform
public import FaceCornerComplete
public import FaceFourChecked

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Orthant Orthant.Matching Orthant.Disphenoid

theorem four_of_max_edge {n : ℕ} (T : FacetSimplex n) (hN : 26 ≤ n+2) (hne : ¬T.Regular)
    (hm : T.weights.M ≤ 6.16*s n) :
    ∃ I : Finset (Fin (n+2)), I.card = 4 ∧ T.internalAngle I < regularAngle I :=
  T.four_of_scalar_tests hN hne hm (T.uniform_extension (by omega)) delta_test Rational.negative_test
    (by norm_num : 0 < 1024) Band.verified_grid

end PachSelection.FacetSimplex
