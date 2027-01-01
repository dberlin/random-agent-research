module

public import CountPressureFrame

@[expose] public section
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

noncomputable section

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

def pressureRow (u : I → E) (θ : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  1 - t * (∑ j, θ j * ⟪u i, u j⟫ ^ 2) - t * (∑ j, θ j * ⟪u i, u j⟫)

theorem pressure_mean_nonneg (u : I → E) (θ : I → ℝ) :
    0 ≤ ∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫) := by
  let w := ∑ i, θ i • u i
  have h : 0 ≤ ⟪w, w⟫ := by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  unfold w at h
  rw [sum_inner] at h
  simp only [real_inner_smul_left] at h
  simpa only [inner_sum, real_inner_smul_right] using h

theorem pressure_slack {u : I → E} {θ : I → ℝ} {t φ q r : ℝ}
    (hq : 0 < q) (hθ : ∀ i, 0 < θ i) :
    (∑ i, θ i * (pressureRow u θ t i - r * (2 - φ / (q * θ i)))) =
      (1 - 2 * r) * (∑ i, θ i) - t * (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫ ^ 2)) -
        t * (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫)) + m * (r * φ / q) := by
  have h (i : I) : θ i * (pressureRow u θ t i - r * (2 - φ / (q * θ i))) =
      (1 - 2 * r) * θ i - t * (θ i * (∑ j, θ j * ⟪u i, u j⟫ ^ 2)) -
      t * (θ i * (∑ j, θ j * ⟪u i, u j⟫)) + r * φ / q := by
    unfold pressureRow
    have hi := hθ i
    field_simp
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end GaussianOrthoplex.Count
