module

public import BoxSurface
public import OffsetIsoperimetry

@[expose] public section
open MeasureTheory Set NormedSpace
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Distinct unit rows, nonempty interior and finite volume. Facet areas are unit-height
orthogonal prism volumes. Equality is a translated orthogonal box with all side lengths equal. -/
theorem polyhedron_isoperimetry {u : α → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : α → ℝ} {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ polyhedron u h)
    (hf : volume (polyhedron u h) ≠ ∞) (hc : Fintype.card α ≤ 2 * d) :
    let a := volume.real (polyhedron u h) ^ ((d : ℝ)⁻¹)
    2 * d * a ^ (d - 1) ≤ polySurface u h ∧
    (polySurface u h = 2 * d * a ^ (d - 1) ↔ IsCubePresentation u h) := by
  intro a
  have hp : 0 < volume.real (polyhedron u h) := by
    apply ENNReal.toReal_pos _ hf
    exact ((Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans hx))).ne'
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have hA : volume.real (polyhedron u h) = a ^ d := (Real.rpow_inv_natCast_pow hp.le (NeZero.ne d)).symm
  obtain ⟨hle, he⟩ := offset_isoperimetry hu hr hx hf hc (polySurface_first_variation hu hinj hr hx hf)
  refine ⟨hle, ?_, ?_⟩
  · intro heq
    obtain ⟨e, _, _, b, f, hh⟩ := he heq
    have hn : BoxNormals u b (f.trans e) := by
      intro i p
      simpa only [normalize_eq_self_of_norm_eq_one (hu _), Equiv.trans_apply] using hh i p
    refine ⟨b, f.trans e, a, hn, ha, ?_⟩
    have hl := box_sides_positive hn hr hx
    have hprod := (box_presented_volume hn h hl).symm.trans hA
    exact (box_surface_equality hl ha hprod).mp ((box_surface hu hinj hr hx hf hn).symm.trans heq)
  · rintro ⟨b, e, L, hn, hL, hl⟩
    have hs := box_sides_positive hn hr hx
    have hprod := (box_presented_volume hn h hs).symm.trans hA
    have hLa : L = a := by
      have hpow : L ^ d = a ^ d := by
        simpa only [hl, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod
      exact le_antisymm ((pow_le_pow_iff_left₀ hL.le ha.le (NeZero.ne d)).mp hpow.le)
        ((pow_le_pow_iff_left₀ ha.le hL.le (NeZero.ne d)).mp hpow.ge)
    exact (box_surface hu hinj hr hx hf hn).trans ((box_surface_equality hs ha hprod).mpr
      (fun i => (hl i).trans hLa))

end GaussianOrthoplex
