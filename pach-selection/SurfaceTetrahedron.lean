module

public import SurfaceVertex
public import PlackettTetrahedron

@[expose] public section
noncomputable section
namespace PachSelection.Spherical
open ApexSection Finset
open OrthantWitness (sphericalMass)

namespace Simplex
variable (S : Simplex 4)

def vertexArea (i : Fin 4) :=
  sphericalMass (S.inward i (frame (S.vertex_exists i).choose_spec.1))

lemma vertexArea_eq (i : Fin 4) : S.vertexArea i = S.angle i :=
  (S.angle_surface i (by decide) (S.vertex_exists i).choose_spec _).symm

def leastArea := univ.inf' univ_nonempty S.vertexArea

lemma leastArea_eq : S.leastArea = S.minimum :=
  congrArg (fun f : Fin 4 → ℝ => univ.inf' univ_nonempty f) (funext S.vertexArea_eq)

end Simplex

/-- Theorem 14 in surface measure: prescribe the spherical volume of
    the tetrahedron itself, maximize its smallest intrinsic tangent angle.
    This is a different optimization problem from Theorem 8. -/
theorem fixed_surface_maximin {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ r ∈ Set.Ioo (-(1:ℝ)/3) 1, ∃ R : Simplex 4, R.Regular r ∧
      sphericalMass (region univ R.normals) = p ∧
      ∀ S : Simplex 4, sphericalMass (region univ S.normals) = p →
        S.leastArea ≤ R.leastArea ∧ (S.leastArea = R.leastArea ↔ S.Congruent R) := by
  obtain ⟨r,hr,R,reg,vol,h⟩ := maximin_volume hp hp'
  refine ⟨r,hr,R,reg,(R.volume_surface (by decide)).symm.trans vol,fun S hv => ?_⟩
  rw [S.leastArea_eq,R.leastArea_eq]
  exact h S ((S.volume_surface (by decide)).trans hv)

end PachSelection.Spherical
