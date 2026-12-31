module

public import PachUnequalSelection
public import PachFloorSelect
public import PachPlusRay
public import ApexUpper

@[expose] public section
noncomputable section
namespace PachSelection
open ApexGap ApexSection
variable {k : ℕ}

/-- The fraction `α₀` from Theorem 1. -/
def alphaZero (k : ℕ) := max (alphaStar k) (alphaPlus k)

lemma alphaZero_pos (hk : 0 < k) : 0 < alphaZero k := (alphaStar_pos hk).trans_le (le_max_left _ _)

theorem weighted_rays_zero (hk : 0 < k) (hg : Gurvits (k+1)) : WeightedRays k (alphaZero k) := by
  rcases le_total (alphaStar k) (alphaPlus k) with h|h
  · rw [alphaZero,max_eq_right h]; exact weighted_rays_plus hk hg
  · rw [alphaZero,max_eq_left h]; exact weighted_rays_star hk hg

/-- Theorem 1, all-dimensional lower bound. No external geometric
comparison is used to prove any of the four lower conclusions. -/
theorem explicit_selection (hk : 0 < k) (hg : Gurvits (k+1)) :
    WeightedSelection k (alphaZero k) ∧ FiniteSelection k (alphaZero k) ∧
      MeasureGuarantees k (alphaZero k) ∧ alphaZero k ≤ selectionConstant k :=
  (weighted_rays_zero hk hg).all_classes (alphaZero_pos hk)

/-- Theorem 1, two-sided explicit bounds, with the analytic inputs for
the translated-ball upper bound confined to their stated dimensions. -/
theorem theorem1_bounds (hk : 0 < k) (hg : Gurvits (k+1))
    (pl : 2 ≤ k → PrekopaLeindler k) (ft : 3 ≤ k → FejesToth (k-1)) :
    max (alphaStar k) (alphaPlus k) ≤ selectionConstant k ∧
    selectionConstant k ≤ regularSolidAngle k :=
  ⟨(explicit_selection hk hg).2.2.2,selectionConstant_le_regularSolidAngle hk pl ft⟩

end PachSelection
