module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace SphericalCovering.AngularLoss

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {X : α → ℝ}

private theorem shifted_fourth_integrable (hX : Measurable X) {y : ℝ}
    (hi : Integrable (fun x => (X x - y)^4) μ) : Integrable (fun x => X x ^ 4) μ := by
  apply ((hi.add (integrable_const (y^4))).const_mul 8).mono' (hX.pow_const 4).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ X x ^ 4)]
  change X x ^ 4 ≤ 8 * ((X x - y)^4 + y^4)
  have h : X x ^ 2 ≤ 2*((X x-y)^2 + y^2) := by nlinarith [sq_nonneg (X x-2*y)]
  have hs := pow_le_pow_left₀ (sq_nonneg _) h 2
  linarith only [hs, sq_nonneg ((X x-y)^2 - y^2)]

private theorem lower_moment (hX : Measurable X) (hi : Integrable (fun x => X x ^ 4) μ)
    {j : ℕ} (hj : j ≤ 4) : Integrable (fun x => X x ^ j) μ := by
  apply (hi.add (integrable_const (1 : ℝ))).mono' (hX.pow_const j).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  change ‖X x ^ j‖ ≤ X x ^ 4 + 1
  rw [norm_pow, Real.norm_eq_abs, ← show |X x| ^ 4 = X x ^ 4 by rw [show 4 = 2 * 2 from rfl,
    pow_mul, sq_abs, ← pow_mul]]
  rcases le_total |X x| 1 with h | h
  · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_left (by positivity))
  · exact (pow_le_pow_right₀ h hj).trans (le_add_of_nonneg_right zero_le_one)

/-- Expanding against an independent copy gives the bound needed for angular
transport without a sharp comparison theorem for nonsymmetric random variables.
The square eliminates the signed third moment. -/
theorem fourth_of_difference (hX : Measurable X)
    (hi : Integrable (fun z : α × α => (X z.1 - X z.2)^4) (μ.prod μ))
    (hd : (∫ x, ∫ y, (X x - X y)^4 ∂μ ∂μ) ≤ 6*(∫ x, ∫ y, (X x - X y)^2 ∂μ ∂μ)^2) :
    Integrable (fun x => X x ^ 4) μ ∧ (∫ x, X x ^ 4 ∂μ) ≤
      12 * (∫ x, X x ^ 2 ∂μ)^2 - 8 * (∫ x, X x ∂μ)^2 * (∫ x, X x ^ 2 ∂μ) := by
  obtain ⟨y, hy⟩ := hi.prod_left_ae.exists
  have h₄ := shifted_fourth_integrable hX (y := X y) hy
  have h₁ : Integrable X μ := by simpa using lower_moment hX h₄ (j := 1) (by decide)
  have h₂ := lower_moment hX h₄ (j := 2) (by decide)
  have h₃ := lower_moment hX h₄ (j := 3) (by decide)
  have plus {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
      Integrable (fun x => f x + g x) μ := hf.add hg
  let m := ∫ x, X x ∂μ
  let s := ∫ x, X x ^ 2 ∂μ
  let t := ∫ x, X x ^ 3 ∂μ
  let u := ∫ x, X x ^ 4 ∂μ
  have hm₂ (a : ℝ) : (∫ y, (a-X y)^2 ∂μ) = a^2 - 2*a*m + s := by
    simp_rw [show ∀ y, (a-X y)^2 = a^2 - 2*a*X y + X y^2 by intro; ring]
    rw [integral_add ((integrable_const _).sub' (h₁.const_mul _)) h₂,
      integral_sub (integrable_const _) (h₁.const_mul _), integral_const_mul]
    simp [s, m]
  have hm₄ (a : ℝ) : (∫ y, (a-X y)^4 ∂μ) = a^4 - 4*a^3*m + 6*a^2*s - 4*a*t + u := by
    simp_rw [show ∀ y, (a-X y)^4 = a^4 - 4*a^3*X y + 6*a^2*X y^2 - 4*a*X y^3 + X y^4
      by intro; ring]
    have h₅ := (integrable_const (μ := μ) (a^4)).sub' (h₁.const_mul (4*a^3))
    have h₆ := plus h₅ (h₂.const_mul (6*a^2))
    rw [integral_add (h₆.sub' (h₃.const_mul _)) h₄, integral_sub h₆ (h₃.const_mul _),
      integral_add h₅ (h₂.const_mul _), integral_sub (integrable_const _) (h₁.const_mul _)]
    simp [integral_const_mul, s, m, t, u]
  have hd₂ : (∫ x, ∫ y, (X x-X y)^2 ∂μ ∂μ) = 2*s - 2*m^2 := by
    simp_rw [hm₂, show ∀ a : ℝ, 2*a*m = 2*m*a by intro; ring]
    rw [integral_add (h₂.sub' (h₁.const_mul _)) (integrable_const _),
      integral_sub h₂ (h₁.const_mul _), integral_const_mul]
    simp [s, m]; ring
  have hd₄ : (∫ x, ∫ y, (X x-X y)^4 ∂μ ∂μ) = 2*u - 8*m*t + 6*s^2 := by
    simp_rw [hm₄, show ∀ a : ℝ, 4*a^3*m = 4*m*a^3 by intro; ring,
      show ∀ a : ℝ, 6*a^2*s = 6*s*a^2 by intro; ring,
      show ∀ a : ℝ, 4*a*t = 4*t*a by intro; ring]
    have h₅ := h₄.sub' (h₃.const_mul (4*m))
    have h₆ := plus h₅ (h₂.const_mul (6*s))
    rw [integral_add (h₆.sub' (h₁.const_mul _)) (integrable_const _),
      integral_sub h₆ (h₁.const_mul _), integral_add h₅ (h₂.const_mul _),
      integral_sub h₄ (h₃.const_mul _)]
    simp [integral_const_mul, s, m, t, u]; ring
  have hsq : 0 ≤ u - 16*m*t + 72*m^2*s - 64*m^3*m + 16*m^4 := by
    have h := integral_nonneg (μ := μ) (fun x => sq_nonneg (X x^2 - 8*m*X x + 4*m^2))
    simp_rw [show ∀ a : ℝ, (a^2 - 8*m*a + 4*m^2)^2 =
      a^4 - 16*m*a^3 + 72*m^2*a^2 - 64*m^3*a + 16*m^4 by intro; ring] at h
    have h₅ := h₄.sub' (h₃.const_mul (16*m))
    have h₆ := plus h₅ (h₂.const_mul (72*m^2))
    rw [integral_add (h₆.sub' (h₁.const_mul _)) (integrable_const _),
      integral_sub h₆ (h₁.const_mul _), integral_add h₅ (h₂.const_mul _),
      integral_sub h₄ (h₃.const_mul _)] at h
    simpa [integral_const_mul, s, m, t, u] using h
  rw [hd₂, hd₄] at hd
  refine ⟨h₄, ?_⟩
  change u ≤ 12*s^2 - 8*m^2*s
  linarith only [hd, hsq]

end SphericalCovering.AngularLoss
