module

public import OffsetBounded
public import OffsetGrowth
public import VolumeTheorem

@[expose] public section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The lower bound for the derivative of offset volume. Equality constrains the normals,
not yet the side lengths or the choice of center. -/
theorem offset_isoperimetry {u : α → E} (hu : ∀ i, ‖u i‖ = 1)
    {h : α → ℝ} {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ polyhedron u h)
    (hf : volume (polyhedron u h) ≠ ∞) (hc : Fintype.card α ≤ 2 * d)
    {S : ℝ} (hS : Tendsto (fun s => (volume.real (polyhedron u (fun i => h i + s)) -
      volume.real (polyhedron u h)) / s) (𝓝[>] (0 : ℝ)) (𝓝 S)) :
    let a := volume.real (polyhedron u h) ^ ((d : ℝ)⁻¹)
    2 * d * a ^ (d - 1) ≤ S ∧
    (S = 2 * d * a ^ (d - 1) → IsTangentBox u (fun _ => 1) 1) := by
  intro a
  have hp : 0 < volume.real (polyhedron u h) := by
    apply ENNReal.toReal_pos _ hf
    exact ((Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩).trans_le
      (measure_mono (Metric.ball_subset_closedBall.trans hx))).ne'
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have hA : volume.real (polyhedron u h) = a ^ d := (Real.rpow_inv_natCast_pow hp.le (NeZero.ne d)).symm
  let P := polyhedron u (fun _ => 1)
  let b := volume.real P ^ ((d : ℝ)⁻¹)
  have hpb : Metric.closedBall 0 1 ⊆ P := by
    intro y hy i
    have hle := (le_abs_self _).trans (abs_real_inner_le_norm (u i) y)
    rw [hu, one_mul] at hle
    exact hle.trans (mem_closedBall_zero_iff.mp hy)
  have hpf : volume P ≠ ∞ := tangent_finite_of_inball hu hr hx hf
  obtain ⟨hl, he⟩ := circumscribed_volume_rows one_pos hc hpb
  have hB : volume.real P = b ^ d := (Real.rpow_inv_natCast_pow measureReal_nonneg (NeZero.ne d)).symm
  have h2 : 2 ≤ b := by
    have hn : 0 ≤ b := Real.rpow_nonneg measureReal_nonneg _
    apply (pow_le_pow_iff_left₀ zero_le_two hn (NeZero.ne d)).mp
    rw [← hB]
    rw [mul_one] at hl
    exact (ENNReal.toReal_ofReal (pow_nonneg zero_le_two d)).symm.trans_le (ENNReal.toReal_mono hpf hl)
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hc' := mul_pos hd (pow_pos ha (d - 1))
  have hlow := offset_first_variation_lower ha (zero_lt_two.trans_le h2) hA hB
    (offset_near_finite h hpf) hS
  have hmul : 2 * (d : ℝ) * a ^ (d - 1) = d * a ^ (d - 1) * 2 := by ring
  rw [hmul]
  refine ⟨(mul_le_mul_of_nonneg_left h2 hc'.le).trans hlow, ?_⟩
  intro hsat
  have heq : b = 2 := le_antisymm ((mul_le_mul_iff_right₀ hc').mp (hlow.trans_eq hsat)) h2
  apply he.mp
  change volume P = _
  rw [← ENNReal.ofReal_toReal hpf, ← measureReal_def, hB, heq, mul_one]

end GaussianOrthoplex
