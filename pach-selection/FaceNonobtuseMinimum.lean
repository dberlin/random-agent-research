module

public import FaceNonobtuseQuadratic

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real

/-- No designated minimizer is needed in the nonobtuse quadratic range. -/
theorem nonobtuse_quadratic_minimum {n q : ℕ} (T : FacetSimplex n)
    (hq : 4 ≤ q) (hqn : q ≤ n) (hk : 4000*q^2 ≤ n+1)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) :=
  T.nonobtuse_quadratic hq hqn hk hd (T.minimum_isLeast hqn)

end PachSelection.FacetSimplex
