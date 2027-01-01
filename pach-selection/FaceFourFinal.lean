module

public import FaceFourMinimum
public import FaceStarComplete

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant FacetWeights

theorem four_strict_26 {n : ℕ} (T : FacetSimplex n) (hN : 26 ≤ n+2) (hne : ¬T.Regular) :
    ∃ I : Finset (Fin (n+2)), I.card = 4 ∧ T.internalAngle I < regularAngle I :=
  T.four_of_mesh hN hne Star.verified_mesh

theorem four_minimum {n : ℕ} (T : FacetSimplex n) (hN : 26 ≤ n+2) :
    let hqn : 4 ≤ n := by omega
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) :=
  T.four_minimum_of_mesh hN Star.verified_mesh

end PachSelection.FacetSimplex
