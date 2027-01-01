module

public import PolyhedronPadding

@[expose] public section
open MeasureTheory Set NormedSpace
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {α : Type*} [Finite α] {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Every far point supplies a half-radius ball far out in the tail of the set. -/
theorem inball_finite_volume_bounded {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : Metric.closedBall 0 t ⊆ polyhedron n h) (hf : volume (polyhedron n h) ≠ ∞) :
    Bornology.IsBounded (polyhedron n h) := by
  have hp : 0 < volume (Metric.ball (0 : E) (t / 2)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (half_pos ht)⟩
  obtain ⟨K, _, hK, hε⟩ := (polyhedron_measurable n h).exists_isCompact_sdiff_lt hf hp.ne'
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine isBounded_iff_forall_norm_le.mpr ⟨2 * R + t, ?_⟩
  intro x hx
  by_contra! hbig
  let z := (1 / 2 : ℝ) • x
  have hz : ‖z‖ = ‖x‖ / 2 := by
    unfold z
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hs : Metric.ball z (t / 2) ⊆ polyhedron n h \ K := by
    intro y hy
    have hy' : ‖y - z‖ < t / 2 := by rwa [← dist_eq_norm]
    constructor
    · intro i
      have h₁ := ball_offset_lower ht hb i
      have h₂ := (le_abs_self _).trans (abs_real_inner_le_norm (n i) (y - z))
      rw [inner_sub_right, show z = (1 / 2 : ℝ) • x from rfl, real_inner_smul_right] at h₂
      linarith only [hx i, h₁, h₂, mul_le_mul_of_nonneg_left hy'.le (norm_nonneg (n i))]
    · intro hyK
      have h₁ := norm_add_le (y - z) (-y)
      rw [show y - z + -y = -z by abel, norm_neg, norm_neg] at h₁
      linarith only [h₁, hz, hbig, hy', hR y hyK]
  rw [← Measure.addHaar_ball_center volume z] at hε
  exact hε.not_ge (measure_mono hs)

omit [Finite α] in
theorem bounded_tangent_coercive {u : α → E}
    (hb : Bornology.IsBounded (polyhedron u (fun _ => 1))) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, x ≠ 0 → ∃ i, c * ‖x‖ < ⟪u i, x⟫ := by
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have hR0 : 0 ≤ R := by
    have h := hR 0 (fun i => by rw [inner_zero_right]; exact zero_le_one)
    rwa [norm_zero] at h
  have hp : 0 < R + 1 := by linarith
  refine ⟨(R + 1)⁻¹, inv_pos.mpr hp, ?_⟩
  intro x hx
  by_contra! hall
  have hm : (R + 1) • normalize x ∈ polyhedron u (fun _ => 1) := by
    intro i
    rw [NormedSpace.normalize, real_inner_smul_right, real_inner_smul_right]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hall i)
      (inv_nonneg.mpr (norm_nonneg _))) hp.le).trans ?_
    rw [mul_left_comm ‖x‖⁻¹, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one,
      mul_inv_cancel₀ hp.ne']
  have h := hR _ hm
  rw [norm_smul, Real.norm_of_nonneg hp.le, norm_normalize hx, mul_one] at h
  linarith

omit [Finite α] in
theorem perturbed_body_bound {u v : α → E} {a : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : ∀ x : E, x ≠ 0 → ∃ i, c * ‖x‖ < ⟪u i, x⟫)
    (hv : ∀ i, ‖u i - v i‖ ≤ c / 2) (ha : ∀ i, a i ≤ 2) :
    polyhedron v a ⊆ Metric.closedBall 0 (4 / c) := by
  intro x hx
  rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
  by_cases hz : x = 0
  · rw [hz, norm_zero, zero_mul]; norm_num
  obtain ⟨i, hi⟩ := hu x hz
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (u i - v i) x)
  rw [inner_sub_left] at h
  linarith only [h, hi, hx i, ha i, mul_le_mul_of_nonneg_right (hv i) (norm_nonneg x)]

end GaussianOrthoplex
