module

public import PachExplicitSelection
public import PachGurvits

@[expose] public section
noncomputable section
namespace PachSelection.ExactFloor
open ApexGap ApexSection
variable {k : ℕ}

/-- Proposition 2 and Theorem 2′ for the original weighted lists, with
the sharp mixed-discriminant estimate proved for the frame law. -/
theorem explicit_rays (hk : 0 < k) :
    WeightedRays k (alphaStar k) ∧ WeightedRays k (alphaPlus k) :=
  ⟨weighted_rays_star hk (gurvits _),weighted_rays_plus hk (gurvits _)⟩

/-- The full all-dimensional lower half of Theorem 1, including strict
interior when every original transversal is affinely independent. -/
theorem lower (hk : 0 < k) :
    WeightedSelection k (alphaZero k) ∧ FiniteSelection k (alphaZero k) ∧
      MeasureGuarantees k (alphaZero k) ∧ alphaZero k ≤ selectionConstant k :=
  explicit_selection hk (gurvits _)

/-- Only the geometric comparison on the upper side uses analytic inputs. -/
theorem bounds (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k) (ft : 3 ≤ k → FejesToth (k-1)) :
    max (alphaStar k) (alphaPlus k) ≤ selectionConstant k ∧ selectionConstant k ≤ regularSolidAngle k :=
  theorem1_bounds hk (gurvits _) pl ft

end PachSelection.ExactFloor
