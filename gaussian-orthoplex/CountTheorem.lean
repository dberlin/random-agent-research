module

public import CountArea
public import CountVolume
public import PolyIsoperimetry

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex.Count

variable {d m : ℕ} [NeZero d] [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

noncomputable def countExponential (d m : ℕ) : ℝ :=
  (2 : ℝ) ^ d * Real.exp ((2 * d - (m : ℝ)) * C)

theorem count_area_strict (hd : 2 ≤ d) (hm : m ≠ 2 * d)
    {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : I → ℝ} {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ polyhedron u h)
    (hf : volume (polyhedron u h) ≠ ∞) :
    countExponential d m < volumeBenchmark d m ∧ volumeBenchmark d m < areaRatio u h := by
  have hp := tangent_finite_of_inball hu hr hx hf
  have hlt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hp).mpr (volume_strict hd hm hu)
  rw [ENNReal.toReal_ofReal (volumeBenchmark_pos d m).le] at hlt
  exact ⟨volumeBenchmark_strict hm, hlt.trans_le (area_ratio_bound hu hinj hr hx hf).1⟩

/-- The two isoperimetric inequalities of the arbitrary-count proposition. Here `m`
counts distinct unit supporting directions, and the surface is the sum of unit-height
orthogonal facet-prism volumes. Neither inequality can saturate off count `2*d`. -/
theorem count_isoperimetry (hd : 2 ≤ d) {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (hinj : Function.Injective u) {h : I → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hx : Metric.closedBall x r ⊆ polyhedron u h) (hf : volume (polyhedron u h) ≠ ∞) :
    countExponential d m ≤ volumeBenchmark d m ∧ volumeBenchmark d m ≤ areaRatio u h ∧
    (areaRatio u h = countExponential d m ↔ IsCubePresentation u h) := by
  by_cases hm : m = 2 * d
  · subst m
    have hv : volumeBenchmark d (2 * d) = 2 ^ d := by
      rw [volumeBenchmark, z_twice, J_zero, mul_zero, Real.exp_zero, mul_one]
    have he : countExponential d (2 * d) = 2 ^ d := by
      rw [countExponential, Nat.cast_mul, Nat.cast_ofNat, sub_self, zero_mul, Real.exp_zero, mul_one]
    rw [he, hv]
    have hp := tangent_finite_of_inball hu hr hx hf
    have hle := ENNReal.toReal_mono hp (volume_count hd hu)
    rw [ENNReal.toReal_ofReal (volumeBenchmark_pos _ _).le, hv] at hle
    have hr' := area_ratio_bound hu hinj hr hx hf
    exact ⟨le_rfl, hle.trans hr'.1, hr'.2.trans
      (polyhedron_isoperimetry hu hinj hr hx hf (by rw [Fintype.card_fin])).2⟩
  obtain ⟨h₁, h₂⟩ := count_area_strict hd hm hu hinj hr hx hf
  refine ⟨h₁.le, h₂.le, iff_of_false (h₁.trans h₂).ne' ?_⟩
  rintro ⟨_, e, _⟩
  exact hm (by simpa only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm d 2]
    using Fintype.card_congr e.symm)

end GaussianOrthoplex.Count
