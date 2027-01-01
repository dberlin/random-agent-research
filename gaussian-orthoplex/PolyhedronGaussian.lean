module

public import PolyhedronRigidity
public import FacetAssembly

@[expose] public section
open MeasureTheory ProbabilityTheory Set NormedSpace
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {α : Type*} [Fintype α] {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- The full row-level rigidity result for arbitrary indexed inequalities. -/
theorem circumscribed_gaussian_rows {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Fintype.card α ≤ 2 * d) (hb : Metric.closedBall 0 t ⊆ polyhedron n h) :
    ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ≤ (stdGaussian E).real (polyhedron n h) ∧
    ((stdGaussian E).real (polyhedron n h) = ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ↔
      IsTangentBox n h t) := by
  let _ := standard_euclidean_open_pos d
  obtain ⟨u, hu, hsub⟩ := tangent_padding ht hc hb
  obtain ⟨hle, heq⟩ := gaussian_orthoplex u hu t ht
  have hm := measureReal_mono (μ := stdGaussian E) hsub
  refine ⟨hle.trans hm, ?_, ?_⟩
  · intro he
    have he' := le_antisymm (hm.trans_eq he) hle
    apply forced_tangent_box hc (heq.mp he')
    intro j
    by_contra hmiss
    have hlt := missing_face_strict (stdGaussian E) ht hb (hu j) hmiss
      (polyhedron_measurable u (fun _ => t)) hsub (fun _ hx => hx j)
    exact hlt.ne (he'.trans he.symm)
  · intro hs
    obtain ⟨v, hsv, hv⟩ := tangent_box_as_cube hs
    rw [hv, signedONB_probability v hsv]

/-- Geometric rigidity: the intersection itself is a rotated cube of inradius `t`. -/
theorem circumscribed_gaussian {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Fintype.card α ≤ 2 * d) (hb : Metric.closedBall 0 t ⊆ polyhedron n h) :
    ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ≤ (stdGaussian E).real (polyhedron n h) ∧
    ((stdGaussian E).real (polyhedron n h) = ((gaussianReal 0 1).real (Icc (-t) t)) ^ d ↔
      ∃ u : I → E, IsSignedONB u ∧ polyhedron n h = {x | ∀ j, ⟪u j, x⟫ ≤ t}) := by
  obtain ⟨hle, heq⟩ := circumscribed_gaussian_rows ht hc hb
  refine ⟨hle, fun he => tangent_box_as_cube (heq.mp he), ?_⟩
  rintro ⟨u, hs, hu⟩
  rw [hu, signedONB_probability u hs]

theorem circumscribed_gaussian_strict_fewer {n : α → E} {h : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : Fintype.card α < 2 * d) (hb : Metric.closedBall 0 t ⊆ polyhedron n h) :
    ((gaussianReal 0 1).real (Icc (-t) t)) ^ d < (stdGaussian E).real (polyhedron n h) := by
  obtain ⟨hle, heq⟩ := circumscribed_gaussian_rows ht hc.le hb
  refine lt_of_le_of_ne hle fun he => ?_
  obtain ⟨e, _⟩ := heq.mp he.symm
  exact hc.ne (by simpa only [Fintype.card_fin] using Fintype.card_congr e.symm)

theorem circumscribed_gaussian_strict_empty [IsEmpty α] (n : α → E) (h : α → ℝ)
    {t : ℝ} (ht : 0 < t) :
    ((gaussianReal 0 1).real (Icc (-t) t)) ^ d < (stdGaussian E).real (polyhedron n h) := by
  apply circumscribed_gaussian_strict_fewer ht
  · rw [Fintype.card_eq_zero]
    exact Nat.mul_pos (by decide : 0 < 2) (Nat.pos_of_ne_zero (NeZero.ne d))
  · exact fun _ _ i => isEmptyElim i

end GaussianOrthoplex
