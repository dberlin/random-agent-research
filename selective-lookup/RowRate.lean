module

public import RowTilt
public import RowRadial

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

variable {I A : Type*} [Fintype I] [Fintype A]

/-- At a stationary tilt the sum of the row derivatives counts each row once. -/
theorem tilt_pairing (p : I → A → ℝ) (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (v : A → ℝ) (θ : ℝ) (hv : ∀ a, v a = θ * ∑ i, p i a / m i)
    (hrow : ∀ i, ∑ a, p i a * tanh (v a) = m i) :
    ∑ a, v a * tanh (v a) = θ * Fintype.card I := by
  calc
    _ = θ * ∑ a, ∑ i, (p i a * tanh (v a)) / m i := by
      simp only [hv, mul_assoc, sum_mul, div_mul_eq_mul_div, mul_sum]
    _ = _ := by
      rw [sum_comm]
      have h (i : I) : (∑ a, p i a * tanh (v a) / m i) = 1 := by
        rw [← sum_div, hrow, div_self (hm i).ne']
      simp only [h, sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- Entropy price and the rounding allowance for a stationary tilt. -/
theorem stationary_budget (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) (v : A → ℝ) {θ D : ℝ} (hθ : 0 < θ)
    (hv : ∀ a, v a = θ * ∑ i, p i a / m i)
    (hrow : ∀ i, ∑ a, p i a * tanh (v a) = m i)
    (hD : ∑ a, (v a * tanh (v a) - log (cosh (v a))) = D) :
    (∑ a, log (cosh (v a))) = θ * Fintype.card I - D ∧
      0 ≤ D ∧ 2 * D ≤ θ * Fintype.card I := by
  have he := tilt_pairing p m hm v θ hv hrow
  have hpos (a : A) : 0 ≤ v a := by
    rw [hv]
    exact mul_nonneg hθ.le (sum_nonneg fun i _ => div_nonneg (hp i a) (hm i).le)
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_sub_distrib, he] at hD
    linarith only [hD]
  · rw [← hD]
    exact sum_nonneg fun a _ => (tiltCost_bounds (hpos a)).1
  · rw [← hD, ← he, mul_sum]
    exact sum_le_sum fun a _ => by linarith only [(tiltCost_bounds (hpos a)).2]

/-- Any positive row scales and dominating radial budget give a certificate.
No choice of optimizer, normalization of rows or parity of t is needed here. -/
theorem rowMoment_le_budget (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (m : I → ℝ) (hm : ∀ i, 0 < m i) (v : A → ℝ) {t : ℕ} (ht : 0 < t)
    {θ D : ℝ} (htθ : (t : ℝ) ≤ θ) (hv : ∀ a, v a = θ * ∑ i, p i a / m i)
    (hD : (∑ a, log (cosh (v a))) ≤ θ * Fintype.card I - D) :
    (𝔼 g, ∏ i, |rowForm (p i) g| ^ t) ≤
      (∏ i, m i ^ t) * (2 : ℝ) ^ Fintype.card I * exp (-(t : ℝ) * D / θ) := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hθ := ht'.trans_le htθ
  have hr := div_nonneg ht'.le hθ.le
  have scale (a : A) : (∑ i, (t : ℝ) * p i a / m i) = (t : ℝ) / θ * v a := by
    rw [hv, ← mul_assoc, div_mul_cancel₀ _ hθ.ne', mul_sum]
    exact sum_congr rfl fun i _ => mul_div_assoc _ _ _
  refine (expect_rowMoment_le_tangent p hp m hm ht).trans ?_
  simp only [scale]
  rw [mul_assoc ((∏ i, m i ^ t) * (2 : ℝ) ^ Fintype.card I)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg
    (prod_nonneg fun i _ => pow_nonneg (hm i).le _) (by positivity))
  refine (mul_le_mul_of_nonneg_left (prod_cosh_scale_le v hr ((div_le_one hθ).mpr htθ))
    (exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hD hr) _).trans ?_
  exact le_of_eq (by field_simp; ring)

end SelectiveLookup
