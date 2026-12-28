module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! The scalar estimates for deletion and contraction use the same curvature
bound. The second derivative is used only in the interior, not at zero. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Set

variable {s x y : ℝ}

private def adjusted (s C z : ℝ) := z ^ s - C / 2 * (z * z)

private theorem adjusted_deriv (hs : 1 ≤ s) (C z : ℝ) :
    HasDerivAt (adjusted s C) (s * z ^ (s - 1) - C * z) z := by
  have sq := ((hasDerivAt_id' z).mul (hasDerivAt_id' z)).const_mul (C / 2)
  rw [show C / 2 * (1 * z + z * 1) = C * z by ring] at sq
  exact (Real.hasDerivAt_rpow_const (x := z) (Or.inr hs)).sub sq

private theorem adjusted_convex (hs : 1 < s) (hs' : s ≤ 2) (x : ℝ) :
    ConvexOn ℝ (Icc 0 x) (adjusted s (s * (s - 1) * x ^ (s - 2))) := by
  let C := s * (s - 1) * x ^ (s - 2)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := fun z => s * z ^ (s - 1) - C * z)
    (f'' := fun z => s * ((s - 1) * z ^ (s - 1 - 1)) - C) ?_ ?_ ?_ ?_
  · exact fun z _ => (adjusted_deriv hs.le C z).continuousAt.continuousWithinAt
  · exact fun z _ => (adjusted_deriv hs.le C z).hasDerivWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have h := (Real.hasDerivAt_rpow_const (x := z) (p := s - 1) (Or.inl hz.1.ne')).const_mul s
    have linear := (hasDerivAt_id' z).const_mul C
    rw [mul_one] at linear
    exact (h.sub linear).hasDerivWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    rw [sub_nonneg, ← mul_assoc, show s - 1 - 1 = s - 2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hz.1 hz.2.le (sub_nonpos.mpr hs'))
      (mul_nonneg (by linarith) (sub_nonneg.mpr hs.le))

/-- A one-sided Taylor bound on every decreasing coordinate of a cover. -/
theorem decrease (hs : 1 < s) (hs' : s ≤ 2) (hy : 0 ≤ y) (h : y ≤ x) :
    s * (s - 1) / 2 * x ^ (s - 2) * (x - y) ^ 2 ≤
      y ^ s - x ^ s + s * x ^ (s - 1) * (x - y) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  have hsl := (adjusted_convex hs hs' x).slope_le_of_hasDerivAt
    ⟨hy, h.le⟩ ⟨hy.trans h.le, le_rfl⟩ h (adjusted_deriv hs.le _ x)
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hsl
  unfold adjusted at hsl
  linarith only [hsl]

/-- The Jensen gap pays for the square of the discarded excess. -/
theorem midpoint_gap (hs : 1 < s) (hs' : s ≤ 2) (hy : 0 ≤ y) (h : y ≤ x) :
    s * (s - 1) / 8 * x ^ (s - 2) * (x - y) ^ 2 ≤
      (x ^ s + y ^ s) / 2 - ((x + y) / 2) ^ s := by
  have hc := (adjusted_convex hs hs' x).2 ⟨hy.trans h, le_rfl⟩ ⟨hy, h⟩
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show (1 : ℝ)/2*x + 1/2*y = (x+y)/2 by ring, adjusted] at hc
  linarith only [hc]

/-- Linear retention and quadratic loss together suffice at every side length;
there is no size hypothesis relating the initial energy to the desired cap. -/
theorem reciprocal_step {M N L m n : ℝ} (hp : 0 < M) (hm : 0 < m)
    (hn : n = m + 1) (hL : 0 ≤ L) (linear : M - N ≤ M / n)
    (quadratic : M - N ≤ L * (M / n) ^ 2) :
    0 < N ∧ 1 / N ≤ 1 / M + (L / m - L / n) := by
  have hn' : 0 < n := by linarith
  have h : (M - N) * n ^ 2 ≤ L * M ^ 2 := by
    rw [div_pow, ← mul_div_assoc] at quadratic
    exact (le_div_iff₀ (sq_pos_of_pos hn')).mp quadratic
  have hmul : M * m ≤ N * n := by
    have hl := (le_div_iff₀ hn').mp linear
    rw [hn] at hl ⊢
    linarith only [hl]
  have hN := pos_of_mul_pos_left ((mul_pos hp hm).trans_le hmul) hn'.le
  refine ⟨hN, ?_⟩
  field_simp
  apply le_of_mul_le_mul_right _ hn'
  subst n
  linarith only [mul_le_mul_of_nonneg_right h hm.le,
    mul_le_mul_of_nonneg_left hmul (mul_nonneg hL hp.le)]

#print axioms decrease
#print axioms midpoint_gap
#print axioms reciprocal_step
end SliceCore.TensorTransport.Power
