module

public import FaceFourReduction
public import FaceCentroidCut
public import FaceMatchingRows
public import FaceCornerChecks

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Finset Orthant Orthant.Matching Orthant.Disphenoid
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ

/-- Conditional reduction with precisely the outstanding geometric
localization, noisy-cut, and finite endpoint arithmetic inputs. -/
theorem four_checked (hN : 26 ≤ n+2) (hne : ¬T.Regular) (hm : T.weights.M ≤ 6.16*s n)
    (noise : ∀ I : Finset ι, I.card = 3 → ∃ z : E,
      (∀ i ∈ I, 0 < T.u i ⬝ᵥ z) ∧
      ∀ j ∉ I, T.u j ⬝ᵥ z < 0 → T.weights.angle (insert j I) ≤ 5/9*T.weights.angle I)
    (rows : ∀ i < 20, Band.row i = true) {x p : ℤ} (summary : Band.Lower (Band.block 10 0) x p)
    (hp : 0 < p) : ∃ I : Finset ι, I.card = 4 ∧ T.internalAngle I < regularAngle I :=
  T.four_of_scalar_tests hN hne hm (T.noisy_extension noise) delta_test Rational.negative_test
    (by norm_num : 0 < 1024) (Band.endpoint_grid rows summary hp)

end PachSelection.FacetSimplex
