module

public import PolyhedronPadding
public import VolumeScale

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace Pointwise ENNReal

namespace GaussianOrthoplex

variable {α : Type*} [Finite α] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [Finite α] in
theorem tangent_finite_of_inball {u : α → E} (hu : ∀ i, ‖u i‖ = 1)
    {h : α → ℝ} {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ polyhedron u h)
    (hf : volume (polyhedron u h) ≠ ∞) : volume (polyhedron u (fun _ => 1)) ≠ ∞ := by
  let P := polyhedron u (fun _ => 1)
  have hsub : r • P ⊆ (x + ·) ⁻¹' polyhedron u h := by
    rintro _ ⟨y, hy, rfl⟩ i
    have hm : x + r • u i ∈ Metric.closedBall x r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr.le, hu, mul_one]
    have hb := hx hm i
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hb
    rw [inner_add_right, real_inner_smul_right]
    exact (add_le_add le_rfl (mul_le_of_le_one_right hr.le (hy i))).trans hb
  have hle := measure_mono (μ := volume) hsub
  rw [measure_preimage_add, volume_scaled P hr] at hle
  intro he
  have hp : volume P = ∞ := he
  rw [hp, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos hr d)).ne'] at hle
  exact hf (top_unique hle)

theorem offset_near_finite {u : α → E} (h : α → ℝ) (hf : volume (polyhedron u (fun _ => 1)) ≠ ∞) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), volume (polyhedron u (fun i => h i + s)) ≠ ∞ := by
  obtain ⟨M, hM⟩ := (finite_range h).bddAbove
  let R := max (M + 1) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfin : volume (R • polyhedron u (fun _ => 1)) ≠ ∞ := by
    rw [volume_scaled _ hR]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs
  refine ne_top_of_le_ne_top hfin (measure_mono ?_)
  intro y hy
  refine mem_smul_set.mpr ⟨R⁻¹ • y, ?_, smul_inv_smul₀ hR.ne' y⟩
  intro i
  rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hR, one_mul]
  exact (hy i).trans ((add_le_add (hM (mem_range_self i)) (show s < 1 from hs).le).trans (le_max_left _ _))

end GaussianOrthoplex
