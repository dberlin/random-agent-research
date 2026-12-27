module

public import Thm5_Tilt

/-!
# Theorem 5, matching descriptions: the probability of the event `A`

`X = ∏_i L_i(g)/m_i`, `A = {X ≥ c₀}` (the paper has `c₀ = 1 - 1/D`). From
`E_μ X ≥ 1` and Hölder with exponents `r = 1 + s` and `r/s`,
`(1 - c₀)^(r/s) ≤ M^(1/s) ν(A)` where `M` bounds `E_ν[exp(rR)|X|^r]`.
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

theorem event_prob_ge {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {d : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (hst : Stationary p d m v θ) {s c0 : ℝ} (hs : 0 < s)
    (hc0 : 0 ≤ c0) (hc1 : c0 < 1) :
    (1 - c0) ^ (1 / s + 1) ≤
      (2 ^ (Fintype.card I + 1) * exp (s * d + (s + (1 + s) / θ) ^ 2 * d)) ^ (1 / s) *
        (((univ.filter fun g : A → Bool => c0 ≤ ∏ i, rowForm (p i) g / m i).card : ℝ) /
          Fintype.card (A → Bool)) := by
  obtain ⟨X, hX⟩ : ∃ X : (A → Bool) → ℝ, X = fun g => ∏ i, rowForm (p i) g / m i := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (A → Bool) → ℝ,
      W = fun g => ∏ a, (1 + tanh (v a) * tableSign (g a)) := ⟨_, rfl⟩
  obtain ⟨Mom, hMom⟩ : ∃ Mom : ℝ,
      Mom = 2 ^ (Fintype.card I + 1) * exp (s * d + (s + (1 + s) / θ) ^ 2 * d) := ⟨_, rfl⟩
  obtain ⟨Nt, hNtdef⟩ : ∃ Nt : ℝ, Nt = Fintype.card (A → Bool) := ⟨_, rfl⟩
  have hXg : ∀ g, ∏ i, rowForm (p i) g / m i = X g := fun g => by rw [hX]
  simp only [hXg]
  rw [← hMom, ← hNtdef]
  have hNt : 0 < Nt := by rw [hNtdef]; exact_mod_cast Fintype.card_pos
  have hMom0 : 0 < Mom := by rw [hMom]; positivity
  have hWexp : ∀ g, W g = exp (rowForm v g - ∑ a, log (cosh (v a))) := fun g => by
    rw [hW]; exact tilt_weight_eq v g
  have hW0 : ∀ g, 0 ≤ W g := fun g => by rw [hWexp]; exact (exp_pos _).le
  have hEW : (Finset.expect univ fun g : A → Bool => W g) = 1 := by
    rw [hW, expect_prod_coord (fun a b => 1 + tanh (v a) * tableSign b)]
    refine prod_eq_one fun a _ => ?_
    have ht : tableSign true = -1 := by simp [tableSign]
    have hf : tableSign false = 1 := by simp [tableSign]
    rw [ht, hf]
    ring
  have hEWX : 1 ≤ Finset.expect univ fun g : A → Bool => W g * X g := by
    have h := tilt_mean_ge p hp (fun a => tanh (v a))
      (fun a => ⟨tanh_nonneg' (hst.v_nonneg hp a), (tanh_lt_one _).le⟩)
    simp only [hst.hrow] at h
    have hm : 0 < ∏ i, m i := prod_pos fun i _ => hst.mpos i
    have e : ∀ g, W g * X g = (W g * ∏ i, rowForm (p i) g) / ∏ i, m i := fun g => by
      rw [hX]
      simp only [prod_div_distrib]
      ring
    simp only [e]
    rw [← expect_div, hW]
    exact (one_le_div hm).mpr h
  have hpt : ∀ g, W g * X g ≤ W g * |X g| * (if c0 ≤ X g then 1 else 0) + c0 * W g := by
    intro g
    by_cases hg : c0 ≤ X g
    · simp only [hg, ↓reduceIte, mul_one]
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (X g)) (hW0 g), mul_nonneg hc0 (hW0 g)]
    · simp only [hg, ↓reduceIte, mul_zero, zero_add]
      nlinarith [mul_le_mul_of_nonneg_left (not_le.mp hg).le (hW0 g)]
  have hmain : (1 - c0) * Nt ≤ ∑ g, W g * |X g| * (if c0 ≤ X g then 1 else 0) := by
    have h1 : (Finset.expect univ fun g : A → Bool => W g * X g) ≤
        (Finset.expect univ fun g : A → Bool =>
          W g * |X g| * (if c0 ≤ X g then 1 else 0)) + c0 := by
      calc _ ≤ Finset.expect univ fun g : A → Bool =>
            (W g * |X g| * (if c0 ≤ X g then 1 else 0) + c0 * W g) :=
            expect_le_expect fun g _ => hpt g
        _ = _ := by rw [expect_add_distrib, ← mul_expect, hEW, mul_one]
    have h2 : 1 - c0 ≤ Finset.expect univ fun g : A → Bool =>
        W g * |X g| * (if c0 ≤ X g then 1 else 0) := by linarith
    rw [expect_eq_sum_div_card, card_univ, ← hNtdef, le_div_iff₀ hNt] at h2
    exact h2
  have hr : 0 < 1 + s := by linarith
  have hq : 0 < 1 / s + 1 := by positivity
  have hconj : (1 + s).HolderConjugate (1 / s + 1) :=
    Real.holderConjugate_iff.mpr ⟨by linarith, by field_simp⟩
  have hol := Real.inner_le_Lp_mul_Lq univ (fun g : A → Bool => W g * |X g|)
    (fun g : A → Bool => if c0 ≤ X g then (1 : ℝ) else 0) hconj
  have hA : ∑ g, abs (W g * abs (X g)) ^ (1 + s) ≤ Nt * Mom := by
    have h := tilt_moment_final hp hst hs.le
    rw [expect_eq_sum_div_card, card_univ, ← hNtdef, div_le_iff₀ hNt, ← hMom] at h
    refine le_trans (le_of_eq (sum_congr rfl fun g _ => ?_)) (by linarith [h] : _ ≤ Nt * Mom)
    rw [abs_of_nonneg (mul_nonneg (hW0 g) (abs_nonneg _)), mul_rpow (hW0 g) (abs_nonneg _),
      hWexp, ← exp_mul, mul_comm (rowForm v g - _), hXg]
  have hB : ∑ g : A → Bool, |if c0 ≤ X g then (1 : ℝ) else 0| ^ (1 / s + 1) =
      ((univ.filter fun g : A → Bool => c0 ≤ X g).card : ℝ) := by
    rw [← sum_boole]
    refine sum_congr rfl fun g _ => ?_
    by_cases hg : c0 ≤ X g
    · simp [hg]
    · simp only [hg, ↓reduceIte, abs_zero]
      exact zero_rpow hq.ne'
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ((univ.filter fun g : A → Bool => c0 ≤ X g).card : ℝ) :=
    ⟨_, rfl⟩
  rw [← hC] at hB ⊢
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have h2 : (1 - c0) * Nt ≤ (Nt * Mom) ^ (1 / (1 + s)) * C ^ (1 / (1 / s + 1)) := by
    refine hmain.trans (hol.trans ?_)
    rw [hB]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow
      (sum_nonneg fun g _ => rpow_nonneg (abs_nonneg _) _) hA (by positivity))
      (rpow_nonneg hC0 _)
  have h3 := rpow_le_rpow (mul_nonneg (sub_nonneg.mpr hc1.le) hNt.le) h2 hq.le
  have e1 : 1 / (1 + s) * (1 / s + 1) = 1 / s := by field_simp
  have e2 : 1 / (1 / s + 1) * (1 / s + 1) = 1 := by field_simp
  rw [mul_rpow (sub_nonneg.mpr hc1.le) hNt.le,
    mul_rpow (rpow_nonneg (by positivity) _) (rpow_nonneg hC0 _), ← rpow_mul (by positivity),
    ← rpow_mul hC0, e1, e2, rpow_one, mul_rpow hNt.le hMom0.le, rpow_add hNt, rpow_one] at h3
  have hP : 0 < Nt ^ (1 / s) := rpow_pos_of_pos hNt _
  have h4 : Nt ^ (1 / s) * ((1 - c0) ^ (1 / s + 1) * Nt) ≤
      Nt ^ (1 / s) * (Mom ^ (1 / s) * C) := by
    calc _ = (1 - c0) ^ (1 / s + 1) * (Nt ^ (1 / s) * Nt) := by ring
      _ ≤ Nt ^ (1 / s) * Mom ^ (1 / s) * C := h3
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 hP
  rw [← mul_div_assoc, le_div_iff₀ hNt]
  exact h5

end

end SelectiveLookup
