module

public import Mathlib

@[expose] public section

open scoped RealInnerProductSpace

namespace GaussianOrthoplex

noncomputable section

variable {d : ℕ}
private def weightedFrame (u : Fin (2 * d) → EuclideanSpace ℝ (Fin d))
    (θ : Fin (2 * d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, (θ i * ⟪x, u i⟫) • u i

variable (u : Fin (2 * d) → EuclideanSpace ℝ (Fin d)) (θ : Fin (2 * d) → ℝ)

private theorem frame_diag (x : EuclideanSpace ℝ (Fin d)) :
    ⟪weightedFrame u θ x, x⟫ = ∑ i, θ i * ⟪x, u i⟫ ^ 2 := by
  rw [weightedFrame, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_comm x (u i), mul_assoc, sq]

private theorem frame_trace (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hA : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫) :
    (∑ k, ⟪weightedFrame u θ (b k), A (b k)⟫) = ∑ i, θ i * ⟪A (u i), u i⟫ := by
  simp only [weightedFrame, sum_inner, real_inner_smul_left]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← b.sum_inner_mul_inner (A (u i)) (u i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [hA (u i) (b k), mul_assoc, mul_comm ⟪b k, u i⟫]

private theorem frame_symm (c : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, weightedFrame u θ y - c • y⟫ = ⟪weightedFrame u θ x - c • x, y⟫ := by
  rw [inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
  congr 1
  simp only [weightedFrame, inner_sum, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm y (u i)]
  ring

/-- Exact squared residual about an arbitrary scalar operator, including its zero set. -/
theorem frame_deficit (hu : ∀ i, ‖u i‖ = 1) (c : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧
      D = (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫ ^ 2)) - 2 * c * (∑ i, θ i) + d * c ^ 2 ∧
      (D = 0 → ∀ x : EuclideanSpace ℝ (Fin d), (∑ i, θ i * ⟪x, u i⟫ ^ 2) = c * ‖x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let A (x : EuclideanSpace ℝ (Fin d)) := weightedFrame u θ x - c • x
  have hA : ∀ x y, ⟪x, A y⟫ = ⟪A x, y⟫ := frame_symm u θ c
  have hnn (k : Fin d) : 0 ≤ ⟪A (b k), A (b k)⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  refine ⟨∑ k, ⟪A (b k), A (b k)⟫, Finset.sum_nonneg (fun k _ => hnn k), ?_, ?_⟩
  · have htr : (∑ k, ⟪weightedFrame u θ (b k), b k⟫) = ∑ i, θ i := by
      simpa only [real_inner_self_eq_norm_sq, hu, one_pow, mul_one] using
        frame_trace u θ b (fun x => x) (fun _ _ => rfl)
    have hd (k : Fin d) : ⟪A (b k), A (b k)⟫ =
        ⟪weightedFrame u θ (b k), A (b k)⟫ - c * (⟪weightedFrame u θ (b k), b k⟫ - c) := by
      change ⟪weightedFrame u θ (b k) - c • b k, A (b k)⟫ = _
      rw [inner_sub_left (𝕜 := ℝ), real_inner_smul_left, hA (b k) (b k)]
      have hdiag : ⟪A (b k), b k⟫ = ⟪weightedFrame u θ (b k), b k⟫ - c := by
        simp only [A, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          b.orthonormal.1 k, one_pow, mul_one]
      rw [hdiag]
    have hi (i : Fin (2 * d)) : θ i * ⟪A (u i), u i⟫ =
        θ i * (∑ j, θ j * ⟪u i, u j⟫ ^ 2) - c * θ i := by
      simp only [A, inner_sub_left, frame_diag, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hu]
      ring
    simp only [hd, Finset.sum_sub_distrib, ← Finset.mul_sum, htr, frame_trace u θ b A hA,
      hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro hD x
    have hz (k : Fin d) : A (b k) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp hD k (Finset.mem_univ k)
      exact inner_self_eq_zero.mp h
    have hx : ⟪A x, x⟫ = 0 := by
      rw [← b.sum_inner_mul_inner (A x) x]
      apply Finset.sum_eq_zero
      intro k _
      rw [← hA x (b k), hz k, inner_zero_right, zero_mul]
    change ⟪weightedFrame u θ x - c • x, x⟫ = 0 at hx
    rw [inner_sub_left, frame_diag, real_inner_smul_left, real_inner_self_eq_norm_sq] at hx
    exact sub_eq_zero.mp hx

end

end GaussianOrthoplex
