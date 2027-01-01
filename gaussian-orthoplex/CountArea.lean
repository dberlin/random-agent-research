module

public import OffsetGrowth
public import OffsetBounded
public import FacetFirstVariation

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex.Count

variable {d m : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

noncomputable def areaRatio (u : I → E) (h : I → ℝ) : ℝ :=
  polySurface u h ^ d / ((d : ℝ) ^ d * volume.real (polyhedron u h) ^ (d - 1))

omit [NeZero d] in
private theorem area_ratio_root {a : ℝ} {u : I → E} {h : I → ℝ}
    (hA : volume.real (polyhedron u h) = a ^ d) :
    areaRatio u h = (polySurface u h / ((d : ℝ) * a ^ (d - 1))) ^ d := by
  rw [areaRatio, hA, div_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d (d - 1)]

/-- Exact Lindelöf reduction, with arbitrary cardinality and the prism-area convention. -/
theorem area_ratio_bound {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : I → ℝ} {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ polyhedron u h)
    (hf : volume (polyhedron u h) ≠ ∞) :
    let a := volume.real (polyhedron u h) ^ ((d : ℝ)⁻¹)
    volume.real (polyhedron u (fun _ => 1)) ≤ areaRatio u h ∧
    (areaRatio u h = 2 ^ d ↔ polySurface u h = 2 * d * a ^ (d - 1)) := by
  intro a
  let P := polyhedron u (fun _ => 1)
  let b := volume.real P ^ ((d : ℝ)⁻¹)
  have hp : 0 < volume.real (polyhedron u h) := by
    apply ENNReal.toReal_pos _ hf
    exact ((Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans hx))).ne'
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have hA : volume.real (polyhedron u h) = a ^ d := (Real.rpow_inv_natCast_pow hp.le (NeZero.ne d)).symm
  have hpf : volume P ≠ ∞ := tangent_finite_of_inball hu hr hx hf
  have hp' : 0 < volume.real P := by
    apply ENNReal.toReal_pos _ hpf
    refine ((Metric.isOpen_ball.measure_pos volume
      ⟨(0 : E), Metric.mem_ball_self one_pos⟩).trans_le (measure_mono ?_)).ne'
    intro y hy i
    have hle := (le_abs_self _).trans (abs_real_inner_le_norm (u i) y)
    rw [hu, one_mul] at hle
    exact hle.trans (mem_ball_zero_iff.mp hy).le
  have hb : 0 < b := Real.rpow_pos_of_pos hp' _
  have hB : volume.real P = b ^ d := (Real.rpow_inv_natCast_pow hp'.le (NeZero.ne d)).symm
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hden := mul_pos hd (pow_pos ha (d - 1))
  have hlow := offset_first_variation_lower ha hb hA hB (offset_near_finite h hpf)
    (polySurface_first_variation hu hinj hr hx hf)
  have hs : b ≤ polySurface u h / (d * a ^ (d - 1)) := (le_div_iff₀' hden).mpr hlow
  have hn := hb.le.trans hs
  rw [area_ratio_root hA]
  constructor
  · exact hB.trans_le (pow_le_pow_left₀ hb.le hs d)
  · have he : polySurface u h / (d * a ^ (d - 1)) = 2 ↔ polySurface u h = 2 * d * a ^ (d - 1) := by
      rw [div_eq_iff hden.ne', mul_assoc (2 : ℝ)]
    rw [← he]
    exact ⟨fun h' => le_antisymm ((pow_le_pow_iff_left₀ hn zero_le_two (NeZero.ne d)).mp h'.le)
      ((pow_le_pow_iff_left₀ zero_le_two hn (NeZero.ne d)).mp h'.ge), fun h' => congrArg (· ^ d) h'⟩

end GaussianOrthoplex.Count
