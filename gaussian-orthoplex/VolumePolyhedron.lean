module

public import VolumeScale
public import PolyhedronPadding
public import FacetAssembly

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Pointwise

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- Volume comparison for any list of unit normals; no boundedness hypothesis. -/
theorem tangent_volume_bound {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal ((2 * t) ^ d) ≤ volume {x | ∀ j, ⟪u j, x⟫ ≤ t} := by
  refine volume_of_gaussian_dilates (measurable_facets u (fun _ => t)) ht ?_
  intro s hs
  refine (gaussian_orthoplex u hu _ (mul_pos hs ht)).1.trans (measureReal_mono ?_)
  intro x hx
  refine mem_smul_set.mpr ⟨s⁻¹ • x, ?_, smul_inv_smul₀ hs.ne' x⟩
  intro i
  rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hs, mul_comm t]
  exact hx i

/-- Includes empty families, repeated normals, zero rows and arbitrary non-tight offsets. -/
theorem circumscribed_volume [NeZero d] {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Fintype.card α ≤ 2 * d) (hb : Metric.closedBall 0 t ⊆ polyhedron n h) :
    ENNReal.ofReal ((2 * t) ^ d) ≤ volume (polyhedron n h) := by
  obtain ⟨u, hu, hsub⟩ := tangent_padding ht hc hb
  exact (tangent_volume_bound hu ht).trans (measure_mono hsub)

end GaussianOrthoplex
