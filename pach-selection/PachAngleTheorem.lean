module

public import PachAngleMinimum
public import PachAngleVertices
public import PachGaussianDirection

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex

open Finset Orthant FacetWeights
variable {n q : ℕ}
local notation "ι" => Fin (n+2)

/-- A codimension-`q` face angle measured by testing an ambient standard
Gaussian against all the inward inequalities. -/
def faceAngles (T : FacetSimplex n) (q : ℕ) : Set ℝ :=
  {r | ∃ I : Finset ι, I.card = q ∧ T.directionAngle I = r}

lemma minimum_isLeast (T : FacetSimplex n) (hqn : q ≤ n) :
    IsLeast (T.faceAngles q) (T.minimumAngle hqn) := by
  obtain ⟨I,hc,he⟩ := T.minimum_attained hqn
  refine ⟨⟨I,hc,(T.directionAngle_eq I (by omega)).trans he⟩,?_⟩
  rintro _ ⟨J,hJ,rfl⟩
  rw [T.directionAngle_eq J (by omega)]
  exact T.minimum_le hqn hJ

/-- Theorem 13, growing codimensions, stated entirely in geometric angles.
The optimizer is regular precisely in the sense of equal edge lengths.
`vertices_bijective` identifies this domain with all affinely independent
labelled vertex lists. -/
theorem growing_maximin (hP : Plackett ι) (hq : 4 ≤ q) (hqn : q ≤ n)
    (h : s n ≤ 1 / (100 * (q : ℝ)^4) ∨ 400 * q^6 ≤ n+1) :
    IsGreatest {r : ℝ | ∃ T : FacetSimplex n, T.Admissible q ∧ IsLeast (T.faceAngles q) r}
      (benchmark hqn) ∧
    ∀ T : FacetSimplex n, T.Admissible q →
      (IsLeast (T.faceAngles q) (benchmark hqn) ↔ T.Regular) := by
  have he : {r : ℝ | ∃ T : FacetSimplex n, T.Admissible q ∧ IsLeast (T.faceAngles q) r} =
      {r : ℝ | ∃ T : FacetSimplex n, T.Admissible q ∧ T.minimumAngle hqn = r} := by
    ext r
    constructor
    · rintro ⟨T,ha,hr⟩
      exact ⟨T,ha,(T.minimum_isLeast hqn).unique hr⟩
    · rintro ⟨T,ha,rfl⟩
      exact ⟨T,ha,T.minimum_isLeast hqn⟩
  rw [he]
  refine ⟨maximum_attained hP hq hqn h, fun T ha => ?_⟩
  rw [← (minimum_comparison hP hq hqn T ha).2]
  exact ⟨fun hmin => (T.minimum_isLeast hqn).unique hmin,
    fun hmin => hmin ▸ T.minimum_isLeast hqn⟩

end PachSelection.FacetSimplex
