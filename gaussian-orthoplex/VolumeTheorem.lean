module

public import VolumeAssembly

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal Pointwise

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem tangent_volume_rigidity {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {t : ℝ} (ht : 0 < t)
    (heq : volume {x | ∀ i, ⟪u i, x⟫ ≤ t} = ENNReal.ofReal ((2 * t)^d)) : IsSignedONB u := by
  have he : {x | ∀ i, ⟪u i, x⟫ ≤ t} = t • polyhedron u (fun _ => 1) := by
    ext x
    constructor
    · intro hx
      refine mem_smul_set.mpr ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' x⟩
      intro i
      rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ ht, one_mul]
      exact hx i
    · rintro ⟨y, hy, rfl⟩ i
      rw [real_inner_smul_right]
      exact mul_le_of_le_one_right ht.le (hy i)
  rw [he, volume_scaled _ ht, mul_comm 2 t, mul_pow, ENNReal.ofReal_mul (pow_nonneg ht.le d)] at heq
  exact unit_tangent_volume_rigidity hu ((ENNReal.mul_right_inj
    (ENNReal.ofReal_pos.mpr (pow_pos ht d)).ne' ENNReal.ofReal_ne_top).mp heq)

/-- Sharp Euclidean volume inequality and complete row rigidity, with redundant rows allowed. -/
theorem circumscribed_volume_rows {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Fintype.card α ≤ 2 * d) (hb : Metric.closedBall 0 t ⊆ polyhedron n h) :
    ENNReal.ofReal ((2 * t) ^ d) ≤ volume (polyhedron n h) ∧
    (volume (polyhedron n h) = ENNReal.ofReal ((2 * t) ^ d) ↔ IsTangentBox n h t) := by
  refine ⟨circumscribed_volume ht hc hb, ?_, ?_⟩
  · intro he
    obtain ⟨u, hu, hsub⟩ := tangent_padding ht hc hb
    have hu' := tangent_volume_rigidity hu ht (le_antisymm ((measure_mono hsub).trans_eq he)
      (tangent_volume_bound hu ht))
    exact forced_tangent_box hc hu' (volume_forces_contact ht hb he hu hsub)
  · intro hs
    obtain ⟨u, hu, he⟩ := tangent_box_as_cube hs
    rw [he, signed_cube_volume hu ht]

theorem circumscribed_volume_sharp {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Fintype.card α ≤ 2 * d) (hb : Metric.closedBall 0 t ⊆ polyhedron n h) :
    ENNReal.ofReal ((2 * t) ^ d) ≤ volume (polyhedron n h) ∧
    (volume (polyhedron n h) = ENNReal.ofReal ((2 * t) ^ d) ↔
      ∃ u : I → E, IsSignedONB u ∧ polyhedron n h = {x | ∀ j, ⟪u j, x⟫ ≤ t}) := by
  obtain ⟨hle, heq⟩ := circumscribed_volume_rows ht hc hb
  refine ⟨hle, fun he => tangent_box_as_cube (heq.mp he), ?_⟩
  rintro ⟨u, hu, he⟩
  rw [he, signed_cube_volume hu ht]

end GaussianOrthoplex
