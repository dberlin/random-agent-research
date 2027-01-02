module

public import SupportingPlane
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.LinearAlgebra.AffineSpace.Independent

@[expose] public section

/-! Support functions of a finite hull and independence on its positive-height faces. -/

namespace SphericalCovering

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a plane of positive height, a vanishing linear combination has
coefficient sum zero, so affine independence suffices. -/
theorem supportingPlane_linearIndependent {v : ι → E} {u : E} {h : ℝ}
    (ha : AffineIndependent ℝ v) (hv : ∀ i, ⟪u, v i⟫ = h) (hh : 0 < h) :
    LinearIndependent ℝ v := by
  refine linearIndependent_iff'.mpr fun s y hy => ha.eq_zero_of_sum_eq_zero ?_ hy
  have hsum := congrArg (fun z : E => ⟪u, z⟫) hy
  simp only [inner_sum, real_inner_smul_right, hv, ← Finset.sum_mul, inner_zero_right] at hsum
  exact (mul_eq_zero.mp hsum).resolve_right hh.ne'

variable {v : ι → E} {r : ℝ}

section FiniteHull

variable [Finite ι] [Nonempty ι]

/-- Support criterion for a finite hull. The nearest point in the hull to an
excluded point would yield a strictly separating direction. Compactness of
the finite hull removes the need for an ambient dimension assumption. -/
theorem closedBall_subset_convexHull_of_support
    (hs : ∀ z : E, ∃ i, r * ‖z‖ ≤ ⟪z, v i⟫) :
    Metric.closedBall (0 : E) r ⊆ convexHull ℝ (Set.range v) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hne := (convexHull_nonempty_iff (𝕜 := ℝ)).mpr (Set.range_nonempty v)
  have hcomp := ((Set.finite_range v).isCompact_convexHull ℝ).isComplete
  have hc := convex_convexHull ℝ (Set.range v)
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcomp hc x
  obtain ⟨i, hi⟩ := hs (x - y)
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hmin (v i)
    (subset_convexHull ℝ _ (Set.mem_range_self i))
  rw [inner_sub_right] at hsep
  have hbound : ⟪x - y, x⟫ ≤ r * ‖x - y‖ := by
    calc
      _ ≤ ‖⟪x - y, x⟫‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖x - y‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ r * ‖x - y‖ := by rw [mul_comm r]; exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  have hxy : x = y := by
    by_contra hne'
    have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne'))
    rw [← real_inner_self_eq_norm_sq, inner_sub_right] at hp
    linarith only [hsep, hi, hbound, hp]
  exact hxy.symm ▸ hy

/-- Conversely the supporting inequality is attained by a site: if all
sites lay strictly below the threshold then so would the whole hull. -/
theorem closedBall_subset_convexHull_iff_support (hr : 0 ≤ r) :
    Metric.closedBall (0 : E) r ⊆ convexHull ℝ (Set.range v) ↔
      ∀ z : E, ∃ i, r * ‖z‖ ≤ ⟪z, v i⟫ := by
  refine ⟨fun h z => ?_, closedBall_subset_convexHull_of_support⟩
  by_cases hz : z = 0
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, by simp [hz]⟩
  have hp := norm_pos_iff.mpr hz
  have hx : (r / ‖z‖) • z ∈ Metric.closedBall (0 : E) r := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hr hp.le), div_mul_cancel₀ _ hp.ne']
  by_contra hn
  have hall : Set.range v ⊆ {w : E | ⟪z, w⟫ < r * ‖z‖} := by
    rintro _ ⟨i, rfl⟩
    exact lt_of_not_ge fun hle => hn ⟨i, hle⟩
  have hl : ⟪z, (r / ‖z‖) • z⟫ < r * ‖z‖ :=
    convexHull_min hall (convex_halfSpace_lt (innerₗ E z).isLinear _) (h hx)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    div_mul_cancel₀ _ hp.ne'] at hl
  exact lt_irrefl _ hl

/-- A closed angular cover forces the entire closed cosine ball into the hull. -/
theorem UnitCapCover.closedBall_subset_convexHull (hc : UnitCapCover v r) (hr : r ≤ Real.pi) :
    Metric.closedBall (0 : E) (Real.cos r) ⊆ convexHull ℝ (Set.range v) :=
  closedBall_subset_convexHull_of_support (hc.support hr)

/-- A positive cosine gives interior in the ambient topology, not merely
relative interior. -/
theorem UnitCapCover.zero_mem_interior (hc : UnitCapCover v r) (hr : r ≤ Real.pi)
    (hpos : 0 < Real.cos r) : (0 : E) ∈ interior (convexHull ℝ (Set.range v)) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.closedBall_mem_nhds _ hpos)
    (hc.closedBall_subset_convexHull hr))

end FiniteHull

/-- Vertices of an affinely independent simplex on a supporting face of
an acute angular cover are linearly independent. -/
theorem UnitCapCover.face_linearIndependent {α : Type*} {u : E} {h : ℝ}
    (hc : UnitCapCover v r) (hr : r ≤ Real.pi) (hpos : 0 < Real.cos r)
    (hu : ‖u‖ = 1) (hs : ∀ i, ⟪u, v i⟫ ≤ h) (f : α → ι)
    (hf : ∀ i, ⟪u, v (f i)⟫ = h) (ha : AffineIndependent ℝ (v ∘ f)) :
    LinearIndependent ℝ (v ∘ f) :=
  supportingPlane_linearIndependent ha hf (hpos.trans_le (hc.height hr hu hs))

end SphericalCovering
