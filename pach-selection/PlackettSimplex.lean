module

public import PlackettPublic
public import CentroidFour
public import PachTheoremThirteen

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Real
variable {n q : ℕ}

/-- Theorem 13 in all three regimes, without external geometric or
    correlation-derivative assumptions. -/
theorem angle_maximin (T : FacetSimplex n) (hq : 4 ≤ q) (hqn : q ≤ n)
    (h : (q = 4 ∧ 140 ≤ n+2) ∨ T.weights.M ≤ 1 / (100 * (q : ℝ)^4) ∨
      (400 * q^6 ≤ n+1 ∧ ∀ i j, i ≠ j → T.dihedral i j ≤ π/2))
    {r : ℝ} (hr : IsLeast (T.faceAngles q) r) :
    r ≤ benchmark hqn ∧ (r = benchmark hqn ↔ T.Regular) :=
  theorem13 (plackett _) grunbaum_four T hq hqn h hr

/-- In codimension four this includes attainment over all simplices. -/
theorem four_attainment (hN : 140 ≤ n+2) :
    IsGreatest {r : ℝ | ∃ T : FacetSimplex n, IsLeast (T.faceAngles 4) r}
      (benchmark (q := 4) (n := n) (by omega)) ∧
    ∀ T : FacetSimplex n,
      IsLeast (T.faceAngles 4) (benchmark (q := 4) (n := n) (by omega)) ↔ T.Regular :=
  four_maximin (plackett _) grunbaum_four hN

end PachSelection.FacetSimplex
