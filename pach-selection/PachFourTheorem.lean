module

public import PachAngleTheorem
public import PachSmallAngle
public import PachModerateAngle
public import PachLargeAngle

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant
variable {n : ℕ}
local notation "ι" => Fin (n+2)

/-- The three correlation ranges cover every nonregular simplex. -/
theorem four_strict (hP : Plackett ι) (hG : GrunbaumFour) (hN : 140 ≤ n+2)
    (T : FacetSimplex n) (hn : ¬T.Regular) :
    T.minimumAngle (q := 4) (by omega) < benchmark (q := 4) (n := n) (by omega) := by
  rcases le_total T.weights.M 0.051 with h|h
  · exact T.minimum_four_small hP hN h hn
  rcases le_total T.weights.M 0.275 with h'|h'
  · exact T.minimum_four_moderate hP hN h h'
  · exact T.minimum_four_large hP hG hN h'

/-- Theorem 13, first assertion. Without restrictions on the simplex, in
ambient dimension at least 139 the greatest minimum codimension-four angle
is the regular value, and exactly the regular simplices attain it. -/
theorem four_maximin (hP : Plackett ι) (hG : GrunbaumFour) (hN : 140 ≤ n+2) :
    IsGreatest {r : ℝ | ∃ T : FacetSimplex n, IsLeast (T.faceAngles 4) r}
      (benchmark (q := 4) (n := n) (by omega)) ∧
    ∀ T : FacetSimplex n,
      IsLeast (T.faceAngles 4) (benchmark (q := 4) (n := n) (by omega)) ↔ T.Regular := by
  have hqn : 4 ≤ n := by omega
  have he (T : FacetSimplex n) (hr : T.Regular) : IsLeast (T.faceAngles 4) (benchmark hqn) := by
    rw [← T.minimum_regular hqn hr]
    exact T.minimum_isLeast hqn
  obtain ⟨U,hu⟩ := regular_exists n
  refine ⟨⟨⟨U,he U hu⟩,?_⟩, fun T => ⟨fun ht => ?_,he T⟩⟩
  · rintro _ ⟨T,ht⟩
    rw [← (T.minimum_isLeast hqn).unique ht]
    by_cases hr : T.Regular
    · exact (T.minimum_regular hqn hr).le
    · exact (four_strict hP hG hN T hr).le
  · by_contra hn
    exact (four_strict hP hG hN T hn).ne ((T.minimum_isLeast hqn).unique ht)

end PachSelection.FacetSimplex
