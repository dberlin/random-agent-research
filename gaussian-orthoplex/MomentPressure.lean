module

public import PressureFrame

@[expose] public section
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

noncomputable section

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

def pressureRow (u : I → E) (θ : I → ℝ) (t : ℝ) (i : I) : ℝ :=
  1 - t * (∑ j, θ j * ⟪u i, u j⟫ ^ 2) - t * (∑ j, θ j * ⟪u i, u j⟫)

private theorem pressure_mean_nonneg (u : I → E) (θ : I → ℝ) :
    0 ≤ ∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫) := by
  let w := ∑ i, θ i • u i
  have h : 0 ≤ ⟪w, w⟫ := by rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  unfold w at h
  rw [sum_inner] at h
  simp only [real_inner_smul_left] at h
  simpa only [inner_sum, real_inner_smul_right] using h

private theorem pressure_slack {u : I → E} {θ : I → ℝ} {t φ q r : ℝ}
    (hq : 0 < q) (hθ : ∀ i, 0 < θ i) :
    (∑ i, θ i * (pressureRow u θ t i - r * (2 - φ / (q * θ i)))) =
      (1 - 2 * r) * (∑ i, θ i) - t * (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫ ^ 2)) -
        t * (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫)) + d * r * (2 * φ / q) := by
  have h (i : I) : θ i * (pressureRow u θ t i - r * (2 - φ / (q * θ i))) =
      (1 - 2 * r) * θ i - t * (θ i * (∑ j, θ j * ⟪u i, u j⟫ ^ 2)) -
      t * (θ i * (∑ j, θ j * ⟪u i, u j⟫)) + r * φ / q := by
    unfold pressureRow
    have hi := hθ i
    field_simp
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The pressure gap is exactly the sum of the weighted marginal slacks,
the squared frame residual and the squared weighted centroid (both scaled by t). -/
theorem pressure_of_moments {u : I → E} {θ : I → ℝ} {t φ q r : ℝ}
    (ht : 0 < t) (hq : 0 < q) (hr : r = 1 - 2 * t * φ / q)
    (hu : ∀ i, ‖u i‖ = 1) (hθ : ∀ i, 0 < θ i)
    (hrow : ∀ i, r * (2 - φ / (q * θ i)) ≤ pressureRow u θ t i) :
    (∑ i, θ i) ≤ 2 * d * φ / q ∧
    ((∑ i, θ i) = 2 * d * φ / q →
      (∀ i, r * (2 - φ / (q * θ i)) = pressureRow u θ t i) ∧
      (∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = (2 * φ / q) * ‖x‖ ^ 2)) := by
  obtain ⟨D, hD, he, hzero⟩ := frame_deficit u θ hu (2 * φ / q)
  let g (i : I) := θ i * (pressureRow u θ t i - r * (2 - φ / (q * θ i)))
  have hg (i : I) : 0 ≤ g i := mul_nonneg (hθ i).le (sub_nonneg.mpr (hrow i))
  have hG : 0 ≤ ∑ i, g i := Finset.sum_nonneg fun i _ => hg i
  have hV := mul_nonneg ht.le (pressure_mean_nonneg u θ)
  have hTD := mul_nonneg ht.le hD
  have hid : 2 * d * φ / q - (∑ i, θ i) = (∑ i, g i) + t * D +
      t * (∑ i, θ i * (∑ j, θ j * ⟪u i, u j⟫)) := by
    unfold g
    rw [pressure_slack hq hθ, he, hr]
    ring
  refine ⟨sub_nonneg.mp (hid.symm ▸ add_nonneg (add_nonneg hG hTD) hV), fun h => ?_⟩
  rw [h, sub_self] at hid
  have hG0 : (∑ i, g i) = 0 := by linarith only [hid, hG, hTD, hV]
  have hD0 : t * D = 0 := by linarith only [hid, hG, hTD, hV]
  refine ⟨fun i => ?_, hzero ((mul_eq_zero.mp hD0).resolve_left ht.ne')⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hg j)).mp hG0 i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hθ i).ne')).symm

end

end GaussianOrthoplex
