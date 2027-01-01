module

public import FaceFourStar
public import FaceCubicGaussian

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant FacetWeights

theorem large_star {n : ℕ} (T : FacetSimplex n) (hN : 26 ≤ n+2) : T.LargeStar :=
  T.large_star_of_comparison hN (T.star_comparison_of_retention (by omega) (Star.cubic_retention n))

theorem four_of_mesh {n : ℕ} (T : FacetSimplex n) (hN : 26 ≤ n+2) (hne : ¬T.Regular)
    (grid : Star.Mesh) :
    ∃ I : Finset (Fin (n+2)), I.card = 4 ∧ T.internalAngle I < regularAngle I :=
  T.four_from_star hN hne grid (T.large_star hN)

end PachSelection.FacetSimplex
