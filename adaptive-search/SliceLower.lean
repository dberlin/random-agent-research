module

public import PoissonBinomial
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! # Lower bound for the central mass of a Poisson binomial law

Log-concavity of `pbin` (by induction through the insert recursion), and the estimate
`P(|X| = K) ≥ (2πe(V + 1/12))^(-1/2)` at an integer mean `K`.

The entropy argument of the paper is carried out discretely: log-concavity gives a
supporting exponential at `K`, hence `∑ q ln q ≤ ln q(K)`; Gibbs' inequality against the
weights `g(c) = exp(-((c-K)² + 1/12)/(2σ²)) / √(2πσ²)`, whose total mass is at most one by
Jensen on unit intervals and the Gaussian integral, gives the lower bound. -/

namespace AdaptiveSearch

open Finset

section LogConcave

variable {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (s : Finset ι)

/-- Total positivity of order two: for `i ≤ j`, `q(i-1) q(j+1) ≤ q(i) q(j)`.  This is
log-concavity together with interval support, and it is preserved by convolution with a
Bernoulli law. -/
theorem pbin_tp (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) :
    ∀ i j : ℤ, i ≤ j → pbin p s (i - 1) * pbin p s (j + 1) ≤ pbin p s i * pbin p s j := by
  induction s using Finset.induction_on with
  | empty =>
    intro i j hij
    rw [pbin_empty, pbin_empty, pbin_empty, pbin_empty]
    by_cases h1 : i - 1 = 0
    · have h2 : ¬ (j + 1 = 0) := by omega
      rw [ite_eq_right h2, mul_zero]
      split_ifs <;> norm_num
    · rw [ite_eq_right h1, zero_mul]
      split_ifs <;> norm_num
  | insert a s ha ih =>
    intro i j hij
    have hp' : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1 := fun j hj => hp j (Finset.mem_insert_of_mem hj)
    have ih := ih hp'
    have hu : 0 ≤ 1 - p a := sub_nonneg.mpr (hp a (Finset.mem_insert_self _ _)).2
    have hv : 0 ≤ p a := (hp a (Finset.mem_insert_self _ _)).1
    simp only [pbin_insert p s ha]
    have e1 : j + 1 - 1 = j := by ring
    have e2 : i - 1 - 1 = i - 2 := by ring
    have e3 : j - 1 + 1 = j := by ring
    rw [e1, e2]
    have A := ih i j hij
    have B := ih (i - 1) (j - 1) (by omega)
    rw [e2, e3] at B
    have C : pbin p s (i - 2) * pbin p s (j + 1) ≤ pbin p s i * pbin p s (j - 1) := by
      rcases eq_or_lt_of_le hij with h | h
      · subst h
        have h3 := ih (i - 1) i (by omega)
        rw [e2] at h3
        linarith [mul_comm (pbin p s (i - 1)) (pbin p s i)]
      · have C1 := ih (i - 1) j (by omega)
        have C2 := ih i (j - 1) (by omega)
        rw [e2] at C1
        rw [e3] at C2
        linarith
    have h1 := mul_le_mul_of_nonneg_left A (mul_nonneg hu hu)
    have h2 := mul_le_mul_of_nonneg_left B (mul_nonneg hv hv)
    have h3 := mul_le_mul_of_nonneg_left C (mul_nonneg hu hv)
    nlinarith [h1, h2, h3]

/-- Log-concavity of the Poisson binomial mass function. -/
theorem pbin_logConcave (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (c : ℤ) :
    pbin p s (c - 1) * pbin p s (c + 1) ≤ pbin p s c ^ 2 := by
  rw [sq]
  exact pbin_tp p s hp c c le_rfl

/-- The support is an integer interval. -/
theorem pbin_pos_of_between (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) {c₁ c c₂ : ℤ} (h₁ : c₁ ≤ c)
    (h₂ : c ≤ c₂) (hc₁ : 0 < pbin p s c₁) (hc₂ : 0 < pbin p s c₂) : 0 < pbin p s c := by
  have key : ∀ n : ℕ, ∀ c₁ c₂ : ℤ, c₂ - c₁ ≤ n → c₁ ≤ c → c ≤ c₂ → 0 < pbin p s c₁ →
      0 < pbin p s c₂ → 0 < pbin p s c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c₁ c₂ hn h₁ h₂ hc₁ hc₂
      rcases eq_or_lt_of_le h₁ with h | h
      · rw [← h]; exact hc₁
      rcases eq_or_lt_of_le h₂ with h' | h'
      · rw [h']; exact hc₂
      have hP := pbin_tp p s hp (c₁ + 1) (c₂ - 1) (by omega)
      rw [show c₁ + 1 - 1 = c₁ by ring, show c₂ - 1 + 1 = c₂ by ring] at hP
      have hpos : 0 < pbin p s (c₁ + 1) * pbin p s (c₂ - 1) :=
        lt_of_lt_of_le (mul_pos hc₁ hc₂) hP
      have ha : 0 < pbin p s (c₁ + 1) := by
        rcases (pbin_nonneg p s hp (c₁ + 1)).eq_or_lt with h0 | h0
        · rw [← h0, zero_mul] at hpos
          exact absurd hpos (lt_irrefl _)
        · exact h0
      have hb : 0 < pbin p s (c₂ - 1) := by
        rcases (pbin_nonneg p s hp (c₂ - 1)).eq_or_lt with h0 | h0
        · rw [← h0, mul_zero] at hpos
          exact absurd hpos (lt_irrefl _)
        · exact h0
      exact ih (n - 2) (by omega) (c₁ + 1) (c₂ - 1) (by omega) (by omega) (by omega) ha hb
  exact key (c₂ - c₁).toNat c₁ c₂ (Int.self_le_toNat _) h₁ h₂ hc₁ hc₂

/-- The integer mean carries positive mass. -/
theorem pbin_mean_pos (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (K : ℕ) (hK : ∑ j ∈ s, p j = K) :
    0 < pbin p s K := by
  have hq := pbin_nonneg p s hp
  have S0 := sum_pbin p s
  have S1 := pbin_mean p s
  rw [hK] at S1
  have hlo : ∃ c : ℤ, c ≤ K ∧ 0 < pbin p s c := by
    by_contra hcon
    have hcon' : ∀ c : ℤ, c ≤ K → pbin p s c = 0 := fun c hc =>
      le_antisymm (not_lt.mp fun h => hcon ⟨c, hc, h⟩) (hq c)
    have hnn : 0 ≤ ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (((c : ℝ) - K - 1) * pbin p s c) := by
      refine Finset.sum_nonneg fun c _ => ?_
      by_cases hc : c ≤ K
      · rw [hcon' c hc, mul_zero]
      · have h1 : (K : ℤ) + 1 ≤ c := by omega
        have h2 : (K : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast h1
        exact mul_nonneg (by linarith) (hq c)
    have he : ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (((c : ℝ) - K - 1) * pbin p s c)
        = ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (c : ℝ) * pbin p s c
          - ((K : ℝ) + 1) * ∑ c ∈ Finset.Icc (0 : ℤ) s.card, pbin p s c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [he, S0, S1] at hnn
    linarith
  have hhi : ∃ c : ℤ, (K : ℤ) ≤ c ∧ 0 < pbin p s c := by
    by_contra hcon
    have hcon' : ∀ c : ℤ, (K : ℤ) ≤ c → pbin p s c = 0 := fun c hc =>
      le_antisymm (not_lt.mp fun h => hcon ⟨c, hc, h⟩) (hq c)
    have hnn : 0 ≤ ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (((K : ℝ) - 1 - c) * pbin p s c) := by
      refine Finset.sum_nonneg fun c _ => ?_
      by_cases hc : (K : ℤ) ≤ c
      · rw [hcon' c hc, mul_zero]
      · have h1 : c + 1 ≤ (K : ℤ) := by omega
        have h2 : (c : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast h1
        exact mul_nonneg (by linarith) (hq c)
    have he : ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (((K : ℝ) - 1 - c) * pbin p s c)
        = ((K : ℝ) - 1) * ∑ c ∈ Finset.Icc (0 : ℤ) s.card, pbin p s c
          - ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (c : ℝ) * pbin p s c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [he, S0, S1] at hnn
    linarith
  obtain ⟨c₁, h₁, hc₁⟩ := hlo
  obtain ⟨c₂, h₂, hc₂⟩ := hhi
  exact pbin_pos_of_between p s hp h₁ h₂ hc₁ hc₂

/-- Supporting exponential at the integer mean, from log-concavity. -/
theorem pbin_support_line (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (K : ℕ)
    (hK : ∑ j ∈ s, p j = K) :
    ∃ θ : ℝ, ∀ c : ℤ, pbin p s c ≤ pbin p s K * Real.exp (θ * ((c : ℝ) - K)) := by
  have hq := pbin_nonneg p s hp
  have hqK := pbin_mean_pos p s hp K hK
  rcases (hq ((K : ℤ) + 1)).eq_or_lt with h0 | h0
  · -- no mass above the mean: the law is the point mass at `K`
    have hup : ∀ c : ℤ, (K : ℤ) < c → pbin p s c = 0 := by
      intro c hc
      by_contra hne
      have hpos : 0 < pbin p s c := lt_of_le_of_ne (hq c) (Ne.symm hne)
      have h1 := pbin_pos_of_between p s hp (c₁ := (K : ℤ)) (c := (K : ℤ) + 1) (c₂ := c)
        (by omega) (by omega) hqK hpos
      rw [← h0] at h1
      exact lt_irrefl _ h1
    have S0 := sum_pbin p s
    have S1 := pbin_mean p s
    rw [hK] at S1
    have hz : ∑ c ∈ Finset.Icc (0 : ℤ) s.card, ((K : ℝ) - c) * pbin p s c = 0 := by
      have he : ∑ c ∈ Finset.Icc (0 : ℤ) s.card, ((K : ℝ) - c) * pbin p s c
          = (K : ℝ) * ∑ c ∈ Finset.Icc (0 : ℤ) s.card, pbin p s c
            - ∑ c ∈ Finset.Icc (0 : ℤ) s.card, (c : ℝ) * pbin p s c := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [he, S0, S1]
      ring
    have hnn : ∀ c ∈ Finset.Icc (0 : ℤ) s.card, 0 ≤ ((K : ℝ) - c) * pbin p s c := by
      intro c _
      by_cases hc : (K : ℤ) < c
      · rw [hup c hc, mul_zero]
      · have h1 : (c : ℝ) ≤ (K : ℝ) := by exact_mod_cast (not_lt.mp hc)
        exact mul_nonneg (by linarith) (hq c)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    have hdown : ∀ c : ℤ, c < (K : ℤ) → pbin p s c = 0 := by
      intro c hc
      by_cases hmem : c ∈ Finset.Icc (0 : ℤ) s.card
      · have h1 := hall c hmem
        have h2 : (c : ℝ) < (K : ℝ) := by exact_mod_cast hc
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact h
      · rw [Finset.mem_Icc] at hmem
        exact pbin_eq_zero p s c (by omega)
    refine ⟨0, fun c => ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one]
    rcases lt_trichotomy c (K : ℤ) with h | h | h
    · rw [hdown c h]; exact hqK.le
    · rw [h]
    · rw [hup c h]; exact hqK.le
  · -- the slope is the ratio `q(K+1)/q(K)`
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = pbin p s ((K : ℤ) + 1) / pbin p s K := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; exact div_pos h0 hqK
    have hrq : r * pbin p s K = pbin p s ((K : ℤ) + 1) := by
      rw [hr]; exact div_mul_cancel₀ _ hqK.ne'
    have hupw : ∀ m : ℕ, pbin p s ((K : ℤ) + m) ≤ pbin p s K * r ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hP : pbin p s K * pbin p s ((K : ℤ) + m + 1)
            ≤ pbin p s ((K : ℤ) + 1) * pbin p s ((K : ℤ) + m) := by
          rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm
            have e : (K : ℤ) + ((0 : ℕ) : ℤ) = K := by simp
            rw [e]
            exact le_of_eq (mul_comm _ _)
          · have h1 := pbin_tp p s hp ((K : ℤ) + 1) ((K : ℤ) + m) (by omega)
            rwa [show (K : ℤ) + 1 - 1 = K by ring] at h1
        rw [show ((K : ℤ) + ((m + 1 : ℕ) : ℤ)) = (K : ℤ) + m + 1 by push_cast; ring]
        refine le_of_mul_le_mul_right ?_ hqK
        calc pbin p s ((K : ℤ) + m + 1) * pbin p s K
            = pbin p s K * pbin p s ((K : ℤ) + m + 1) := mul_comm _ _
          _ ≤ pbin p s ((K : ℤ) + 1) * pbin p s ((K : ℤ) + m) := hP
          _ = r * pbin p s K * pbin p s ((K : ℤ) + m) := by rw [hrq]
          _ ≤ r * pbin p s K * (pbin p s K * r ^ m) :=
            mul_le_mul_of_nonneg_left ih (mul_pos hr0 hqK).le
          _ = pbin p s K * r ^ (m + 1) * pbin p s K := by ring
    have hdn : ∀ m : ℕ, pbin p s ((K : ℤ) - m) * r ^ m ≤ pbin p s K := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hP := pbin_tp p s hp ((K : ℤ) - m) (K : ℤ) (by omega)
        rw [show ((K : ℤ) - ((m + 1 : ℕ) : ℤ)) = (K : ℤ) - m - 1 by push_cast; ring]
        refine le_of_mul_le_mul_right ?_ hqK
        calc pbin p s ((K : ℤ) - m - 1) * r ^ (m + 1) * pbin p s K
            = (pbin p s ((K : ℤ) - m - 1) * pbin p s ((K : ℤ) + 1)) * r ^ m := by
              rw [← hrq]; ring
          _ ≤ (pbin p s ((K : ℤ) - m) * pbin p s K) * r ^ m :=
            mul_le_mul_of_nonneg_right hP (pow_nonneg hr0.le m)
          _ = (pbin p s ((K : ℤ) - m) * r ^ m) * pbin p s K := by ring
          _ ≤ pbin p s K * pbin p s K := mul_le_mul_of_nonneg_right ih hqK.le
    refine ⟨Real.log r, fun c => ?_⟩
    have hexp : ∀ m : ℕ, Real.exp (Real.log r * (m : ℝ)) = r ^ m := by
      intro m
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log hr0]
    rcases le_total (K : ℤ) c with h | h
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, c = (K : ℤ) + m := ⟨(c - K).toNat, by omega⟩
      subst hm
      rw [show (((K : ℤ) + (m : ℤ) : ℤ) : ℝ) - K = (m : ℝ) by push_cast; ring, hexp]
      exact hupw m
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, c = (K : ℤ) - m := ⟨((K : ℤ) - c).toNat, by omega⟩
      subst hm
      rw [show (((K : ℤ) - (m : ℤ) : ℤ) : ℝ) - K = -(m : ℝ) by push_cast; ring, mul_neg,
        Real.exp_neg, hexp, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hr0 m)]
      exact hdn m

/-- Gibbs' inequality against exponential-quadratic weights of total mass at most one. -/
theorem slice_gibbs (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (K : ℕ) (hK : ∑ j ∈ s, p j = K)
    (b ℓ : ℝ)
    (hG : ∑ c ∈ Finset.Icc (0 : ℤ) s.card,
        Real.exp (-b * (((c : ℝ) - K) ^ 2 + 1 / 12) - ℓ) ≤ 1) :
    -b * (∑ j ∈ s, p j * (1 - p j) + 1 / 12) - ℓ ≤ Real.log (pbin p s K) := by
  obtain ⟨θ, hθ⟩ := pbin_support_line p s hp K hK
  have hqK := pbin_mean_pos p s hp K hK
  have S0 := sum_pbin p s
  have S1 := pbin_mean p s
  have S2 := pbin_variance p s
  rw [hK] at S1 S2
  have hterm : ∀ c ∈ Finset.Icc (0 : ℤ) s.card,
      (-b) * (((c : ℝ) - K) ^ 2 * pbin p s c) + (-b / 12 - ℓ) * pbin p s c ≤
        (Real.log (pbin p s K) - θ * K - 1) * pbin p s c + θ * ((c : ℝ) * pbin p s c)
          + Real.exp (-b * (((c : ℝ) - K) ^ 2 + 1 / 12) - ℓ) := by
    intro c _
    rcases (pbin_nonneg p s hp c).eq_or_lt with h0 | h0
    · rw [← h0]
      simp only [mul_zero, add_zero, zero_add]
      exact (Real.exp_pos _).le
    · obtain ⟨L, hL⟩ : ∃ L : ℝ, L = -b * (((c : ℝ) - K) ^ 2 + 1 / 12) - ℓ := ⟨_, rfl⟩
      rw [← hL]
      have h1 : Real.log (pbin p s c) ≤ Real.log (pbin p s K) + θ * ((c : ℝ) - K) := by
        have h := Real.log_le_log h0 (hθ c)
        rwa [Real.log_mul hqK.ne' (Real.exp_pos _).ne', Real.log_exp] at h
      have h2 : L - Real.log (pbin p s c) ≤ Real.exp L / pbin p s c - 1 := by
        have h := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos L) h0)
        rwa [Real.log_div (Real.exp_pos L).ne' h0.ne', Real.log_exp] at h
      have h3 : pbin p s c * (L - Real.log (pbin p s c)) ≤ Real.exp L - pbin p s c := by
        have h := mul_le_mul_of_nonneg_left h2 h0.le
        have e : pbin p s c * (Real.exp L / pbin p s c - 1) = Real.exp L - pbin p s c := by
          field_simp
        rwa [e] at h
      have h4 := mul_le_mul_of_nonneg_left h1 h0.le
      subst hL
      nlinarith [h3, h4]
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [S0, S1, S2] at hsum
  linarith

end LogConcave

section Gaussian

/-- Jensen on a unit interval: the Gaussian weight at the centre, damped by the variance
`1/12` of the uniform law, is at most the integral over the interval. -/
theorem exp_le_integral_unit (b m : ℝ) :
    Real.exp (-b * (m ^ 2 + 1 / 12))
      ≤ ∫ x in (m - 1 / 2)..(m + 1 / 2), Real.exp (-b * x ^ 2) := by
  have hpt : ∀ x : ℝ,
      Real.exp (-b * (m ^ 2 + 1 / 12)) * (1 + b * (m ^ 2 + 1 / 12)) +
          (-(Real.exp (-b * (m ^ 2 + 1 / 12)) * b)) * x ^ 2
        ≤ Real.exp (-b * x ^ 2) := by
    intro x
    have h1 := Real.add_one_le_exp (-b * x ^ 2 - -b * (m ^ 2 + 1 / 12))
    have h2 : Real.exp (-b * x ^ 2)
        = Real.exp (-b * (m ^ 2 + 1 / 12)) * Real.exp (-b * x ^ 2 - -b * (m ^ 2 + 1 / 12)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-b * (m ^ 2 + 1 / 12))).le
    linarith
  have hc1 : Continuous fun x : ℝ =>
      Real.exp (-b * (m ^ 2 + 1 / 12)) * (1 + b * (m ^ 2 + 1 / 12)) +
          (-(Real.exp (-b * (m ^ 2 + 1 / 12)) * b)) * x ^ 2 := by fun_prop
  have hc2 : Continuous fun x : ℝ => Real.exp (-b * x ^ 2) := by fun_prop
  have hint : ∫ x in (m - 1 / 2)..(m + 1 / 2),
      (Real.exp (-b * (m ^ 2 + 1 / 12)) * (1 + b * (m ^ 2 + 1 / 12)) +
          (-(Real.exp (-b * (m ^ 2 + 1 / 12)) * b)) * x ^ 2)
      = Real.exp (-b * (m ^ 2 + 1 / 12)) := by
    refine (intervalIntegral.integral_add (μ := MeasureTheory.volume)
      (f := fun _ : ℝ => Real.exp (-b * (m ^ 2 + 1 / 12)) * (1 + b * (m ^ 2 + 1 / 12)))
      (g := fun x : ℝ => (-(Real.exp (-b * (m ^ 2 + 1 / 12)) * b)) * x ^ 2)
      intervalIntegrable_const
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
    simp only [smul_eq_mul]
    norm_num
    ring
  calc Real.exp (-b * (m ^ 2 + 1 / 12))
      = ∫ x in (m - 1 / 2)..(m + 1 / 2),
          (Real.exp (-b * (m ^ 2 + 1 / 12)) * (1 + b * (m ^ 2 + 1 / 12)) +
            (-(Real.exp (-b * (m ^ 2 + 1 / 12)) * b)) * x ^ 2) := hint.symm
    _ ≤ ∫ x in (m - 1 / 2)..(m + 1 / 2), Real.exp (-b * x ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _) (fun x _ => hpt x)

/-- Left edge of the unit cell centred at `k - K`. -/
noncomputable def cellEdge (K : ℝ) (k : ℕ) : ℝ := (k : ℝ) - K - 1 / 2

theorem sum_exp_le_gaussian {b : ℝ} (hb : 0 < b) (K : ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, Real.exp (-b * (((k : ℝ) - K) ^ 2 + 1 / 12))
      ≤ Real.sqrt (Real.pi / b) := by
  have hc : Continuous fun x : ℝ => Real.exp (-b * x ^ 2) := by fun_prop
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun x : ℝ => Real.exp (-b * x ^ 2)) (μ := MeasureTheory.volume)
    (a := cellEdge K) (n := N) (fun k _ => hc.intervalIntegrable _ _)
  have h0N : cellEdge K 0 ≤ cellEdge K N := by
    unfold cellEdge
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    push_cast
    linarith
  calc ∑ k ∈ Finset.range N, Real.exp (-b * (((k : ℝ) - K) ^ 2 + 1 / 12))
      ≤ ∑ k ∈ Finset.range N,
          ∫ x in (cellEdge K k)..(cellEdge K (k + 1)), Real.exp (-b * x ^ 2) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := exp_le_integral_unit b ((k : ℝ) - K)
        have e1 : (k : ℝ) - K - 1 / 2 = cellEdge K k := rfl
        have e2 : (k : ℝ) - K + 1 / 2 = cellEdge K (k + 1) := by
          unfold cellEdge; push_cast; ring
        rwa [e1, e2] at h
    _ = ∫ x in (cellEdge K 0)..(cellEdge K N), Real.exp (-b * x ^ 2) := hsum
    _ = ∫ x in Set.Ioc (cellEdge K 0) (cellEdge K N), Real.exp (-b * x ^ 2) :=
      intervalIntegral.integral_of_le h0N
    _ ≤ ∫ x : ℝ, Real.exp (-b * x ^ 2) :=
      MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
    _ = Real.sqrt (Real.pi / b) := integral_gaussian b

theorem sum_Icc_eq_sum_range (n : ℕ) (f : ℤ → ℝ) :
    ∑ c ∈ Finset.Icc (0 : ℤ) n, f c = ∑ k ∈ Finset.range (n + 1), f k := by
  refine Finset.sum_nbij' (fun c => c.toNat) (fun k => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    rw [Finset.mem_Icc] at hc
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro c hc
    rw [Finset.mem_Icc] at hc
    exact Int.toNat_of_nonneg hc.1
  · intro k _
    exact Int.toNat_natCast k
  · intro c hc
    rw [Finset.mem_Icc] at hc
    rw [Int.toNat_of_nonneg hc.1]

/-- The discretised Gaussian weights have total mass at most one. -/
theorem gauss_sum_le_one {b : ℝ} (hb : 0 < b) (K : ℝ) (n : ℕ) :
    ∑ c ∈ Finset.Icc (0 : ℤ) n,
      Real.exp (-b * (((c : ℝ) - K) ^ 2 + 1 / 12) - Real.log (Real.sqrt (Real.pi / b))) ≤ 1 := by
  have hpos : 0 < Real.sqrt (Real.pi / b) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)
  rw [sum_Icc_eq_sum_range]
  simp only [Int.cast_natCast, Real.exp_sub, Real.exp_log hpos]
  rw [← Finset.sum_div, div_le_one hpos]
  exact sum_exp_le_gaussian hb K (n + 1)

end Gaussian

section Main

variable {ι : Type*} [DecidableEq ι] (p : ι → ℝ) (s : Finset ι)

/-- **Slice estimate.**  At an integer mean `K` the Poisson binomial mass is at least
`(2πe(V + 1/12))^(-1/2)`, `V` the variance. -/
theorem slice_lower (hp : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1) (K : ℕ) (hK : ∑ j ∈ s, p j = K) :
    1 / Real.sqrt (2 * Real.pi * Real.exp 1 * (∑ j ∈ s, p j * (1 - p j) + 1 / 12))
      ≤ pbin p s K := by
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∑ j ∈ s, p j * (1 - p j) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [hV]
    exact Finset.sum_nonneg fun j hj => mul_nonneg (hp j hj).1 (sub_nonneg.mpr (hp j hj).2)
  have hqK := pbin_mean_pos p s hp K hK
  have hσ : 0 < V + 1 / 12 := by linarith
  have hne : V + 1 / 12 ≠ 0 := hσ.ne'
  have hb : 0 < 1 / (2 * (V + 1 / 12)) := one_div_pos.mpr (by linarith)
  have hD : Real.pi / (1 / (2 * (V + 1 / 12))) = 2 * Real.pi * (V + 1 / 12) := by
    rw [div_div_eq_mul_div, div_one]; ring
  have hDpos : 0 < 2 * Real.pi * (V + 1 / 12) := mul_pos (mul_pos two_pos Real.pi_pos) hσ
  have hG := gauss_sum_le_one hb (K : ℝ) s.card
  have hmain := slice_gibbs p s hp K hK (1 / (2 * (V + 1 / 12)))
    (Real.log (Real.sqrt (Real.pi / (1 / (2 * (V + 1 / 12)))))) hG
  rw [← hV, hD, Real.log_sqrt hDpos.le] at hmain
  have hb2 : -(1 / (2 * (V + 1 / 12))) * (V + 1 / 12) = -(1 / 2) := by
    field_simp
  rw [hb2] at hmain
  rw [← hV]
  have hA : 0 < 2 * Real.pi * Real.exp 1 * (V + 1 / 12) :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos 1)) hσ
  have hlogA : Real.log (2 * Real.pi * Real.exp 1 * (V + 1 / 12))
      = 1 + Real.log (2 * Real.pi * (V + 1 / 12)) := by
    rw [show 2 * Real.pi * Real.exp 1 * (V + 1 / 12)
        = Real.exp 1 * (2 * Real.pi * (V + 1 / 12)) by ring,
      Real.log_mul (Real.exp_pos 1).ne' hDpos.ne', Real.log_exp]
  have hs : 0 < Real.sqrt (2 * Real.pi * Real.exp 1 * (V + 1 / 12)) := Real.sqrt_pos.mpr hA
  rw [one_div, ← Real.log_le_log_iff (inv_pos.mpr hs) hqK, Real.log_inv, Real.log_sqrt hA.le,
    hlogA]
  linarith

end Main

section Corollary

variable {W K : ℕ}

theorem variance_le (_hKW : K ≤ W) (p : Fin W → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hK : ∑ j, p j = K) : ∑ j, p j * (1 - p j) ≤ (W : ℝ) - K := by
  calc ∑ j, p j * (1 - p j) ≤ ∑ j : Fin W, (1 - p j) :=
        Finset.sum_le_sum fun j _ => by nlinarith [(hp j).1, (hp j).2]
    _ = (W : ℝ) - K := by
        rw [Finset.sum_sub_distrib, hK]
        simp

theorem slice_lower_R (hKW : K ≤ W) (p : Fin W → ℝ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (hK : ∑ j, p j = K) :
    1 / (5 * Real.sqrt ((W : ℝ) - K + 1)) ≤ pbin p Finset.univ K := by
  have hV := variance_le hKW p hp hK
  have hV0 : 0 ≤ ∑ j, p j * (1 - p j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2)
  have hsl := slice_lower p Finset.univ (fun j _ => hp j) K hK
  refine le_trans ?_ hsl
  have hA : 0 < 2 * Real.pi * Real.exp 1 * (∑ j, p j * (1 - p j) + 1 / 12) :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Real.exp_pos 1)) (by linarith)
  have h3 : 2 * Real.pi * Real.exp 1 ≤ 25 := by
    have h : Real.pi * Real.exp 1 ≤ 3.15 * 2.7182818286 :=
      mul_le_mul Real.pi_lt_d2.le Real.exp_one_lt_d9.le (Real.exp_pos 1).le (by norm_num)
    norm_num at h
    linarith
  have hle : 2 * Real.pi * Real.exp 1 * (∑ j, p j * (1 - p j) + 1 / 12)
      ≤ 25 * ((W : ℝ) - K + 1) := by
    calc 2 * Real.pi * Real.exp 1 * (∑ j, p j * (1 - p j) + 1 / 12)
        ≤ 25 * (∑ j, p j * (1 - p j) + 1 / 12) :=
          mul_le_mul_of_nonneg_right h3 (by linarith)
      _ ≤ 25 * ((W : ℝ) - K + 1) := by linarith
  have h5 : 5 * Real.sqrt ((W : ℝ) - K + 1) = Real.sqrt (25 * ((W : ℝ) - K + 1)) := by
    rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [h5]
  exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hA) (Real.sqrt_le_sqrt hle)

end Corollary

end AdaptiveSearch
