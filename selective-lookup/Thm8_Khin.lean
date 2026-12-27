module

public import Bonami

/-!
# Theorem 8: the interpolation step of the attainment construction

Paper, "Attainment": `‖P‖₂ ≤ ‖P‖₁^{1/3} ‖P‖₄^{2/3} ≤ ‖P‖₁^{1/3} 3^{n/3} ‖P‖₂^{2/3}`,
so `E|P| ≥ 3^{-n} ‖P‖₂` for a polynomial of degree at most `n` in the table signs.
The interpolation is carried out by the pointwise inequality
`3 τ² x² - x⁴ ≤ 2 τ³ |x|`, which is `|x| (|x| - τ)² (|x| + 2τ) ≥ 0`.

Also the elementary bound `‖P‖₂² ≥ 1/K` for a mean of `K` characters.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {A : Type*} [Fintype A]

theorem tableMean_eq_expect (f : (A → Bool) → ℝ) : tableMean f = 𝔼 g, f g := by
  rw [tableMean, Finset.expect_eq_sum_div_card, card_univ]
  congr 1
  simp

/-- The pointwise interpolation inequality. -/
theorem interp_pointwise (x τ : ℝ) (hτ : 0 ≤ τ) :
    3 * τ ^ 2 * x ^ 2 - x ^ 4 ≤ 2 * τ ^ 3 * |x| := by
  have hx : 0 ≤ |x| := abs_nonneg x
  have h2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h4 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, h2]
  have hprod : 0 ≤ |x| * ((|x| - τ) ^ 2 * (|x| + 2 * τ)) := by positivity
  nlinarith [hprod, h2, h4]

/-- `E|P| ≥ 3^{-k} ‖P‖₂` for a polynomial of degree at most `k`. -/
theorem sqrt_le_expect_abs (c : Finset A → ℝ) {k : ℕ}
    (hc : ∀ T, k < T.card → c T = 0) :
    Real.sqrt (∑ T, c T ^ 2) ≤ 3 ^ k * 𝔼 g : A → Bool, |∑ T, c T * fiberCharacter T g| := by
  set P : (A → Bool) → ℝ := fun g => ∑ T, c T * fiberCharacter T g with hPdef
  set S2 : ℝ := ∑ T, c T ^ 2 with hS2def
  have hS2nn : 0 ≤ S2 := sum_nonneg fun T _ => sq_nonneg _
  set c3 : ℝ := 3 ^ k with hc3def
  have hc3 : 0 < c3 := by positivity
  set u : ℝ := Real.sqrt S2 with hudef
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hS2u : S2 = u ^ 2 := (Real.sq_sqrt hS2nn).symm
  set EA : ℝ := 𝔼 g : A → Bool, |P g| with hEAdef
  have hEA : 0 ≤ EA := expect_nonneg fun g _ => abs_nonneg _
  have h2 : (𝔼 g : A → Bool, P g ^ 2) = S2 := fiberCharacter_parseval c
  have h4 : (𝔼 g : A → Bool, P g ^ 4) ≤ (c3 * S2) ^ 2 := by
    have hb := bonami_even c hc (p := 4) (by decide) (by norm_num)
    rw [tableMean_eq_expect] at hb
    norm_num at hb
    exact hb
  have hint : 3 * (c3 * u) ^ 2 * S2 - (𝔼 g : A → Bool, P g ^ 4) ≤ 2 * (c3 * u) ^ 3 * EA := by
    have hpt : ∀ g : A → Bool,
        3 * (c3 * u) ^ 2 * P g ^ 2 - P g ^ 4 ≤ 2 * (c3 * u) ^ 3 * |P g| :=
      fun g => interp_pointwise (P g) (c3 * u) (by positivity)
    have hle := Finset.expect_le_expect (s := (univ : Finset (A → Bool)))
      (fun g _ => hpt g)
    rw [Finset.expect_sub_distrib, ← Finset.mul_expect, ← Finset.mul_expect, h2] at hle
    exact hle
  have key : 2 * c3 ^ 2 * u ^ 4 ≤ 2 * c3 ^ 3 * u ^ 3 * EA := by
    rw [hS2u] at h4 hint
    nlinarith [h4, hint]
  rcases eq_or_lt_of_le hu with h0 | hpos
  · rw [← h0]
    positivity
  · have hpos3 : 0 < 2 * c3 ^ 2 * u ^ 3 := by positivity
    have hmul : (2 * c3 ^ 2 * u ^ 3) * u ≤ (2 * c3 ^ 2 * u ^ 3) * (c3 * EA) := by
      calc (2 * c3 ^ 2 * u ^ 3) * u = 2 * c3 ^ 2 * u ^ 4 := by ring
        _ ≤ 2 * c3 ^ 3 * u ^ 3 * EA := key
        _ = (2 * c3 ^ 2 * u ^ 3) * (c3 * EA) := by ring
    exact le_of_mul_le_mul_left hmul hpos3

/-- A mean of at most `K` characters has squared norm at least `1/K`. -/
theorem card_inv_le_sum_sq (p : Finset A → ℝ) (S : Finset (Finset A))
    (_hp : ∀ T, 0 ≤ p T) (hsupp : ∀ T, T ∉ S → p T = 0) (hsum : ∑ T, p T = 1) :
    (1 : ℝ) / S.card ≤ ∑ T, p T ^ 2 := by
  have hS : ∑ T ∈ S, p T = 1 := by
    rw [← hsum]
    exact sum_subset (subset_univ S) fun T _ hT => hsupp T hT
  have hcs : (∑ T ∈ S, p T) ^ 2 ≤ (S.card : ℝ) * ∑ T ∈ S, p T ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [hS, one_pow] at hcs
  have hsub : ∑ T ∈ S, p T ^ 2 ≤ ∑ T, p T ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun T _ _ => sq_nonneg _
  have hcard : 0 < (S.card : ℝ) := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [card_eq_zero] at h
      rw [h] at hS
      simp at hS
    · exact_mod_cast h
  rw [div_le_iff₀ hcard]
  calc (1 : ℝ) ≤ (S.card : ℝ) * ∑ T ∈ S, p T ^ 2 := hcs
    _ ≤ (∑ T, p T ^ 2) * S.card := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hsub hcard.le

end

end ReadPrice

end SelectiveLookup
