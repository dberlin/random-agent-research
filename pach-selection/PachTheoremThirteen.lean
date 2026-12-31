module

public import PachFourTheorem

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant FacetWeights Real
variable {n q : ℕ}
local notation "ι" => Fin (n+2)

/-- The interior dihedral angle, supplementary to the angle between the
outward unit normals. -/
def dihedral (T : FacetSimplex n) (i j : ι) := arccos (-(T.u i ⬝ᵥ T.u j))

lemma dihedral_nonobtuse (T : FacetSimplex n) (i j : ι) :
    T.dihedral i j ≤ π/2 ↔ T.u i ⬝ᵥ T.u j ≤ 0 := by
  rw [dihedral, arccos_le_pi_div_two, neg_nonneg]

/-- Theorem 13 in all three regimes. Here the ambient dimension is `n+1`
and the number of facets is `n+2`. The quantity compared to the regular
benchmark is any least member of the set of actual Gaussian face angles. -/
theorem theorem13 (hP : Plackett ι) (hG : GrunbaumFour) (T : FacetSimplex n)
    (hq : 4 ≤ q) (hqn : q ≤ n)
    (h : (q = 4 ∧ 140 ≤ n+2) ∨ T.weights.M ≤ 1 / (100 * (q : ℝ)^4) ∨
      (400 * q^6 ≤ n+1 ∧ ∀ i j, i ≠ j → T.dihedral i j ≤ π/2))
    {r : ℝ} (hr : IsLeast (T.faceAngles q) r) :
    r ≤ benchmark hqn ∧ (r = benchmark hqn ↔ T.Regular) := by
  rw [← (T.minimum_isLeast hqn).unique hr]
  rcases h with ⟨rfl,hN⟩|hm|⟨hk,hd⟩
  · by_cases hreg : T.Regular
    · have he := T.minimum_regular hqn hreg
      exact ⟨he.le,iff_of_true he hreg⟩
    · have he := four_strict hP hG hN T hreg
      exact ⟨he.le,iff_of_false he.ne hreg⟩
  · apply minimum_comparison hP hq hqn T
    exact Or.inl (fun _ _ hij => (edge_le T.weights.x hij).trans hm)
  · apply minimum_comparison hP hq hqn T
    exact Or.inr ⟨hk,fun i j hij => (T.dihedral_nonobtuse i j).mp (hd i j hij)⟩

end PachSelection.FacetSimplex
