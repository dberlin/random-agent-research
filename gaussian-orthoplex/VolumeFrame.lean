module

public import VolumeAxial

@[expose] public section
open MeasureTheory NormedSpace
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem volume_frame_of_balance {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    {θ : I → ℝ} (hb : ∀ p : E, ‖p‖ = 1 → ∀ b : ℝ,
      (∑ i, θ i * (⟪u i, p⟫ ^ 2 + b * ⟪u i, p⟫)) = 1) :
    (∑ i, θ i) = d ∧ (∀ x : E, (∑ i, θ i * ⟪u i, x⟫) = 0) ∧
      ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2 := by
  have h₀ (p : E) (hp : ‖p‖ = 1) : (∑ i, θ i * ⟪u i, p⟫ ^ 2) = 1 := by
    simpa only [zero_mul, add_zero] using hb p hp 0
  have h₁ (p : E) (hp : ‖p‖ = 1) : (∑ i, θ i * ⟪u i, p⟫) = 0 := by
    have h := hb p hp 1
    simp only [one_mul, mul_add, Finset.sum_add_distrib, h₀ p hp] at h
    linarith only [h]
  have h₂ (x : E) : (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    calc
      _ = ∑ i, ‖x‖ ^ 2 * (θ i * ⟪u i, normalize x⟫ ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [real_inner_comm (u i) x, show ⟪u i, x⟫ = ‖x‖ * ⟪u i, normalize x⟫ by
          rw [← real_inner_smul_right, norm_smul_normalize]]
        ring
      _ = _ := by rw [← Finset.mul_sum, h₀ _ (norm_normalize hx), mul_one]
  refine ⟨?_, ?_, h₂⟩
  · let b := EuclideanSpace.basisFun (Fin d) ℝ
    calc
      _ = ∑ i, ∑ j, θ i * ⟪b j, u i⟫ ^ 2 := by
        simp only [← Finset.mul_sum, b.sum_sq_inner_right, hu, one_pow, mul_one]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [h₂, b.orthonormal.1, one_pow, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
  · intro x
    by_cases hx : x = 0
    · simp [hx]
    calc
      _ = ∑ i, ‖x‖ * (θ i * ⟪u i, normalize x⟫) := by
        apply Finset.sum_congr rfl
        intro i _
        have hscale : ‖x‖ * ⟪u i, normalize x⟫ = ⟪u i, x⟫ := by
          rw [← real_inner_smul_right, norm_smul_normalize]
        rw [mul_left_comm ‖x‖, hscale]
      _ = 0 := by rw [← Finset.mul_sum, h₁ _ (norm_normalize hx), mul_zero]

theorem volume_stationary_frame {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {R : ℝ} (hR : ControlsTangent u R) (heq : volume (polyhedron u (fun _ => 1)) = ENNReal.ofReal ((2:ℝ)^d)) :
    let θ (i : I) := volumeSection u R i 1 / volume.real (polyhedron u (fun _ => 1))
    (∑ i, θ i) = d ∧ (∀ x : E, (∑ i, θ i * ⟪u i, x⟫) = 0) ∧
      ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2 := by
  intro θ
  let M := volume.real (polyhedron u (fun _ => 1))
  have hm : 0 < M := by
    unfold M
    rw [measureReal_def, heq, ENNReal.toReal_ofReal (pow_nonneg zero_le_two d)]
    exact pow_pos zero_lt_two d
  apply volume_frame_of_balance hu
  intro p hp b
  calc
    _ = (∑ i, (⟪u i, p⟫ ^ 2 + b * ⟪u i, p⟫) * volumeSection u R i 1) / M := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      unfold θ M
      ring
    _ = 1 := by rw [volume_axial_balance hu hinj hR heq hp b]; exact div_self hm.ne'

end GaussianOrthoplex
