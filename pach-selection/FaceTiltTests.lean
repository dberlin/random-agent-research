module

public import FaceTiltExcess
public import FaceLayerMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Real Finset GramLift.Layer
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

theorem row_tests_of_lower (hqn : q ≤ n) (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) {η : ℝ}
    (hr : ∀ I : Finset ι, I.card ≤ q → exp (-η*I.card) ≤ ratio I T.weights.covariance) :
    RowTests T.weights.signedEntry q (π*η) := by
  have hn (i j) (h : i ≠ j) : 0 ≤ T.weights.x i j := neg_nonneg.mpr ((T.dihedral_nonobtuse i j).mp (hd i j h))
  intro I hi
  have hp := T.gram_positive I (by omega)
  exact ⟨T.weights.row_mass_test hp hn (hr I hi),T.weights.excess_row_test hp hn (hr I hi)⟩

theorem logarithmic_of_lower (hq : 4 ≤ q) (hqn : q ≤ n)
    (hs : 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ (n:ℝ)+2-q)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2)
    (hr : benchmark hqn ≤ T.minimumAngle hqn → ∀ I : Finset ι, I.card ≤ q →
      exp (-((q:ℝ)/((n:ℝ)+2-q))*I.card) ≤ ratio I T.weights.covariance) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) :=
  T.logarithmic_of_tests hq hqn hs hd (fun h => T.row_tests_of_lower hqn hd (hr h))

end PachSelection.FacetSimplex
