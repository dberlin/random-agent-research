module

public import PolyhedronPadding

@[expose] public section
open MeasureTheory ProbabilityTheory Set NormedSpace Filter Topology
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {α : Type*} {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem strict_at_contact {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : Metric.closedBall 0 t ⊆ polyhedron n h) {w : E} (hw : ‖w‖ = 1)
    (hmiss : ¬∃ i, n i ≠ 0 ∧ normalize (n i) = w ∧ h i = ‖n i‖ * t)
    (i : α) (hi : n i ≠ 0) : ⟪n i, t • w⟫ < h i := by
  have hle := ball_offset_lower ht hb i
  have hn := norm_normalize hi
  rw [normal_split, real_inner_smul_right]
  by_cases he : normalize (n i) = w
  · have hne : h i ≠ ‖n i‖ * t := fun hh => hmiss ⟨i, hi, he, hh⟩
    rw [he, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    exact lt_of_le_of_ne hle hne.symm
  have hlt : ⟪normalize (n i), w⟫ < 1 := lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one hn hw)
    (fun h => he ((inner_eq_one_iff_of_norm_eq_one hn hw).mp h))
  exact (mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right ht hlt) (norm_pos_iff.mpr hi)).trans_le hle

/-- A missing tangent inequality leaves a genuine open ball beyond its contact plane.
Zero rows are omitted from the strict constraints and then reinserted using ball containment. -/
theorem missing_face_ball [Finite α] {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : Metric.closedBall 0 t ⊆ polyhedron n h) {w : E} (hw : ‖w‖ = 1)
    (hmiss : ¬∃ i, n i ≠ 0 ∧ normalize (n i) = w ∧ h i = ‖n i‖ * t) :
    ∃ x : E, ∃ ε : ℝ, 0 < ε ∧
      Metric.ball x ε ⊆ polyhedron n h \ {y | ⟪w, y⟫ ≤ t} := by
  let U := {y | ∀ i, n i ≠ 0 → ⟪n i, y⟫ < h i}
  have ho : IsOpen U := by
    unfold U
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  have hmem : t • w ∈ U := strict_at_contact ht hb hw hmiss
  have hc : Continuous (fun s : ℝ => s • w) := by fun_prop
  have he : ∀ᶠ s in 𝓝[>] t, s • w ∈ U :=
    mem_nhdsWithin_of_mem_nhds ((ho.preimage hc).mem_nhds hmem)
  obtain ⟨s, hs, hsu⟩ := (eventually_mem_nhdsWithin.and he).exists
  have ho' : IsOpen {y : E | t < ⟪w, y⟫} :=
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  have hsw : t < ⟪w, s • w⟫ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow, mul_one]
    exact hs
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp ((ho.inter ho').mem_nhds
    (show s • w ∈ U ∩ {y | t < ⟪w, y⟫} from ⟨hsu, hsw⟩))
  refine ⟨s • w, ε, hε, fun y hy => ⟨?_, (show t < ⟪w, y⟫ from (hsub hy).2).not_ge⟩⟩
  intro i
  by_cases hi : n i = 0
  · have hl := ball_offset_lower ht hb i
    simpa only [hi, inner_zero_left, norm_zero, zero_mul] using hl
  exact ((hsub hy).1 i hi).le

theorem missing_face_strict [Finite α] (μ : Measure E) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : Metric.closedBall 0 t ⊆ polyhedron n h) {w : E} (hw : ‖w‖ = 1)
    (hmiss : ¬∃ i, n i ≠ 0 ∧ normalize (n i) = w ∧ h i = ‖n i‖ * t)
    {A : Set E} (hm : MeasurableSet A) (hp : A ⊆ polyhedron n h) (hwA : A ⊆ {y | ⟪w, y⟫ ≤ t}) :
    μ.real A < μ.real (polyhedron n h) := by
  obtain ⟨x, ε, hε, hsub⟩ := missing_face_ball ht hb hw hmiss
  have hball := Metric.isOpen_ball.measure_pos μ ⟨x, Metric.mem_ball_self hε⟩
  have hpos : 0 < μ (polyhedron n h \ A) := hball.trans_le (measure_mono
    fun _ hx => ⟨(hsub hx).1, fun ha => (hsub hx).2 (hwA ha)⟩)
  rw [← sub_pos, ← measureReal_sdiff hp hm]
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end GaussianOrthoplex
