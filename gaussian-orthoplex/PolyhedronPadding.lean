module

public import Mathlib

@[expose] public section
open MeasureTheory ProbabilityTheory Set NormedSpace
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {α : Type*} {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def polyhedron (n : α → E) (h : α → ℝ) : Set E := {x | ∀ i, ⟪n i, x⟫ ≤ h i}

theorem polyhedron_measurable [Finite α] (n : α → E) (h : α → ℝ) :
    MeasurableSet (polyhedron n h) := by
  unfold polyhedron
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun _ =>
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem normal_split (w x : E) : ⟪w, x⟫ = ‖w‖ * ⟪normalize w, x⟫ := by
  rw [← real_inner_smul_left, norm_smul_normalize]

theorem ball_offset_lower {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hb : Metric.closedBall 0 t ⊆ polyhedron n h) (i : α) : ‖n i‖ * t ≤ h i := by
  by_cases hi : n i = 0
  · have hz := hb (Metric.mem_closedBall_self ht.le) i
    simpa only [hi, inner_zero_left, norm_zero, zero_mul] using hz
  have hn := norm_normalize hi
  have hm : t • normalize (n i) ∈ Metric.closedBall (0 : E) t := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg ht.le, hn, mul_one]
  have hl := hb hm i
  rwa [normal_split, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hl

theorem tangent_padding [Fintype α] [NeZero d] {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Fintype.card α ≤ 2 * d) (hb : Metric.closedBall 0 t ⊆ polyhedron n h) :
    ∃ u : I → E, (∀ i, ‖u i‖ = 1) ∧ {x | ∀ i, ⟪u i, x⟫ ≤ t} ⊆ polyhedron n h := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card α ≤ Fintype.card I by rwa [Fintype.card_fin])
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let z : {v : E // ‖v‖ = 1} := ⟨b 0, b.orthonormal.1 0⟩
  let v (i : α) : {v : E // ‖v‖ = 1} :=
    if hi : n i = 0 then z else ⟨normalize (n i), norm_normalize hi⟩
  let u := Function.extend e v (fun _ => z)
  refine ⟨fun j => (u j).val, fun j => (u j).property, ?_⟩
  intro x hx i
  refine le_trans ?_ (ball_offset_lower ht hb i)
  by_cases hi : n i = 0
  · simp [hi]
  have hh : ⟪(u (e i)).val, x⟫ ≤ t := hx (e i)
  rw [show u (e i) = v i from e.injective.extend_apply v _ i] at hh
  simp only [v, dite_eq_right hi] at hh
  rw [normal_split]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

end GaussianOrthoplex
