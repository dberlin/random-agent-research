module

public import SurfaceRadial
public import PachLiftChart
public import LogApex

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexSection Finset LiftBound
open OrthantWitness (sphericalMass)
variable {k : ℕ} (x : Fin (k+1) → V k)

def vertexMass (i : Fin (k+1)) := sphericalMass (unitTrace (ballCone x i 0))

theorem vertexMass_eq (hk : 0 < k) (hx : AffineIndependent ℝ x) (i : Fin (k+1)) :
    vertexMass x i = vertexSolidAngle x i :=
  (closed_trace hk (radial_cone x i)
    ((closed_cone x (BodyCone.augmented_ne x hx) i).measurableSet.preimage measurable_subtype_coe)).symm

/-- Theorem 9 with the spherical measure of each actual tangent cone.
    A displaced intersection is not radial; this conversion is used only
    at apex zero. -/
theorem euclidean_surface (hk : 0 < k) (hx : AffineIndependent ℝ x) :
    (∏ i, vertexMass x i) ^ (1/(↑(k+1 : ℕ):ℝ)) ≤ regularSolidAngle k ∧
      ((∏ i, vertexMass x i) ^ (1/(↑(k+1 : ℕ):ℝ)) = regularSolidAngle k ↔ ApexRegular x) ∧
      (∃ i, vertexMass x i ≤ regularSolidAngle k) ∧
      ((∀ i, regularSolidAngle k ≤ vertexMass x i) ↔ ApexRegular x) := by
  rw [show vertexMass x = vertexSolidAngle x from funext (vertexMass_eq x hk hx)]
  obtain ⟨le,eq⟩ := vertex_mean hk x hx
  exact ⟨le,eq,vertex_minimum hk x hx⟩

end PachSelection.LogLift
