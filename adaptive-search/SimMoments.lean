module

public import SimDefs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Moments of the global score of the simultaneous simulation (proof of Theorem 2):
normalisation of the simulation law, `E H = E Y` and the bound on `E H²`. -/

namespace AdaptiveSearch

open Finset

section Abstract

variable {Ω : Type*} [Fintype Ω] {m : ℕ}

theorem prod_fin_split (S : Finset (Fin m)) (g : Fin m → ℝ) (B : ℝ)
    (h : ∀ a, a ∉ S → g a = B) : ∏ a, g a = (∏ a ∈ S, g a) * B ^ (Sᶜ).card := by
  have h2 : ∏ a ∈ Sᶜ, g a = B ^ (Sᶜ).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl (fun a ha => h a (Finset.mem_compl.mp ha))
  rw [← Finset.prod_mul_prod_compl S g, h2]

/-- First moment of `(1/m) (∏ U_a) ∑ Y_a` under a product weight when `E U = 1`. -/
theorem pi_first_moment (π U Y : Ω → ℝ) (hU : ∑ x, π x * U x = 1) (hm : 1 ≤ m) :
    ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * ((1 / (m : ℝ)) * (∏ a, U (ω a)) * ∑ a, Y (ω a)) =
      ∑ x, π x * (U x * Y x) := by
  classical
  have key : ∀ b : Fin m, ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * (∏ a, U (ω a)) * Y (ω b) =
      ∑ x, π x * (U x * Y x) := by
    intro b
    have e : ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * (∏ a, U (ω a)) * Y (ω b) =
        ∏ a : Fin m, ∑ x, π x * U x * (if a = b then Y x else 1) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    rw [e, prod_fin_split {b} _ 1 (fun a ha => by
      have hab : a ≠ b := by simpa using ha
      simp [hab, hU])]
    simp [mul_assoc]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * ((1 / (m : ℝ)) * (∏ a, U (ω a)) * ∑ a, Y (ω a))
      = (1 / (m : ℝ)) * ∑ b : Fin m, ∑ ω : Fin m → Ω,
          (∏ a, π (ω a)) * (∏ a, U (ω a)) * Y (ω b) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [← Finset.mul_sum]; ring
    _ = _ := by
        simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Second moment of `(1/m) (∏ U_a) ∑ Y_a` under a product weight. -/
theorem pi_second_moment (π U Y : Ω → ℝ) (hπ : ∀ x, 0 ≤ π x) {u : ℝ}
    (hu : ∑ x, π x * U x ^ 2 = u) (hu1 : 1 ≤ u) (hm : 1 ≤ m) :
    ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * ((1 / (m : ℝ)) * (∏ a, U (ω a)) * ∑ a, Y (ω a)) ^ 2 ≤
      Real.exp (m * (u - 1)) *
        ((∑ x, π x * (U x ^ 2 * Y x ^ 2)) / m + (∑ x, π x * (U x ^ 2 * Y x)) ^ 2) := by
  classical
  have hA2 : 0 ≤ ∑ x, π x * (U x ^ 2 * Y x ^ 2) :=
    sum_nonneg fun x _ => mul_nonneg (hπ x) (by positivity)
  generalize hA2' : ∑ x, π x * (U x ^ 2 * Y x ^ 2) = A2 at hA2 ⊢
  generalize hA1' : ∑ x, π x * (U x ^ 2 * Y x) = A1
  generalize hK : Real.exp (m * (u - 1)) = K
  have hK0 : 0 ≤ K := hK ▸ (Real.exp_pos _).le
  have hpow : ∀ n, n ≤ m → u ^ n ≤ K := by
    intro n hn
    calc u ^ n ≤ u ^ m := pow_le_pow_right₀ hu1 hn
      _ ≤ (Real.exp (u - 1)) ^ m :=
        pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (u - 1); linarith) m
      _ = K := by rw [← hK, ← Real.exp_nat_mul]
  have key : ∀ b c : Fin m,
      ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * (∏ a, U (ω a) ^ 2) * (Y (ω b) * Y (ω c)) =
      ∏ a : Fin m, ∑ x, π x * U x ^ 2 *
        ((if a = b then Y x else 1) * (if a = c then Y x else 1)) := by
    intro b c
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  have bound : ∀ b c : Fin m,
      ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * (∏ a, U (ω a) ^ 2) * (Y (ω b) * Y (ω c)) ≤
        (if b = c then K * A2 else 0) + K * A1 ^ 2 := by
    intro b c
    rw [key]
    by_cases hbc : b = c
    · subst hbc
      rw [prod_fin_split {b} _ u (fun a ha => by
        have hab : a ≠ b := by simpa using ha
        simp [hab, hu])]
      have e : ∑ x, π x * U x ^ 2 * (Y x * Y x) = A2 := by
        rw [← hA2']; exact sum_congr rfl fun x _ => by ring
      simp only [prod_singleton, ite_true, e]
      have h1 := hpow ({b}ᶜ : Finset (Fin m)).card
        ((Finset.card_le_univ ({b}ᶜ : Finset (Fin m))).trans_eq (Fintype.card_fin m))
      have h2 : 0 ≤ K * A1 ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hA2]
    · rw [prod_fin_split {b, c} _ u (fun a ha => by
        have hab : a ≠ b ∧ a ≠ c := by simpa using ha
        simp [hab.1, hab.2, hu])]
      have e1 : ∑ x, π x * U x ^ 2 * (Y x * 1) = A1 := by
        rw [← hA1']; exact sum_congr rfl fun x _ => by ring
      have e2 : ∑ x, π x * U x ^ 2 * (1 * Y x) = A1 := by
        rw [← hA1']; exact sum_congr rfl fun x _ => by ring
      have hcb : ¬ c = b := fun h => hbc h.symm
      simp only [prod_pair hbc, ite_true, hbc, hcb, ite_false, e1, e2, zero_add]
      have h1 := hpow ({b, c}ᶜ : Finset (Fin m)).card
        ((Finset.card_le_univ ({b, c}ᶜ : Finset (Fin m))).trans_eq (Fintype.card_fin m))
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg A1)]
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  calc ∑ ω : Fin m → Ω, (∏ a, π (ω a)) * ((1 / (m : ℝ)) * (∏ a, U (ω a)) * ∑ a, Y (ω a)) ^ 2
      = (1 / (m : ℝ)) ^ 2 * ∑ b : Fin m, ∑ c : Fin m, ∑ ω : Fin m → Ω,
          (∏ a, π (ω a)) * (∏ a, U (ω a) ^ 2) * (Y (ω b) * Y (ω c)) := by
        have e : ∀ ω : Fin m → Ω,
            (∏ a, π (ω a)) * ((1 / (m : ℝ)) * (∏ a, U (ω a)) * ∑ a, Y (ω a)) ^ 2 =
            (1 / (m : ℝ)) ^ 2 * ∑ b : Fin m, ∑ c : Fin m,
              (∏ a, π (ω a)) * (∏ a, U (ω a) ^ 2) * (Y (ω b) * Y (ω c)) := by
          intro ω
          rw [mul_pow, mul_pow, ← Finset.prod_pow, sq (∑ a, Y (ω a)), Finset.sum_mul_sum]
          simp_rw [← Finset.mul_sum]
          ring
        rw [Finset.sum_congr rfl fun ω _ => e ω, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ ≤ (1 / (m : ℝ)) ^ 2 * ∑ b : Fin m, ∑ c : Fin m,
          ((if b = c then K * A2 else 0) + K * A1 ^ 2) := by
        gcongr with b _ c _
        exact bound b c
    _ = K * (A2 / m + A1 ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end Abstract

section Concrete

variable {σ : Type*} [Fintype σ] {d : ℕ} (q : σ → ℝ) (m : ℕ) (δ : ℕ → ℝ)

theorem survP_pos (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (k : ℕ) : 0 < survP m δ k := by
  have : 0 ≤ (m : ℝ) * ∑ ℓ ∈ range k, δ ℓ :=
    mul_nonneg (Nat.cast_nonneg m) (sum_nonneg fun ℓ _ => hδ0 ℓ)
  exact one_div_pos.mpr (by linarith)

theorem survP_succ (k : ℕ) :
    survP m δ (k + 1) = 1 / ((1 + m * ∑ ℓ ∈ range k, δ ℓ) + m * δ k) := by
  unfold survP
  rw [Finset.sum_range_succ, mul_add, add_assoc]

theorem survP_succ_le (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (k : ℕ) : survP m δ (k + 1) ≤ survP m δ k := by
  rw [survP_succ]
  have h1 : 0 ≤ (m : ℝ) * ∑ ℓ ∈ range k, δ ℓ :=
    mul_nonneg (Nat.cast_nonneg m) (sum_nonneg fun ℓ _ => hδ0 ℓ)
  have h2 : 0 ≤ (m : ℝ) * δ k := mul_nonneg (Nat.cast_nonneg m) (hδ0 k)
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem survP_gap (hm : 1 ≤ m) (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (k : ℕ) (hk : 0 < δ k) :
    0 < survP m δ k - survP m δ (k + 1) ∧
      survP m δ k ^ 2 / (survP m δ k - survP m δ (k + 1)) - survP m δ k = 1 / (m * δ k) := by
  rw [survP_succ]
  have hA : 0 < 1 + (m : ℝ) * ∑ ℓ ∈ range k, δ ℓ := by
    have : 0 ≤ (m : ℝ) * ∑ ℓ ∈ range k, δ ℓ :=
      mul_nonneg (Nat.cast_nonneg m) (sum_nonneg fun ℓ _ => hδ0 ℓ)
    linarith
  have hc : 0 < (m : ℝ) * δ k := mul_pos (Nat.cast_pos.mpr (by omega)) hk
  have h1 : survP m δ k = 1 / (1 + (m : ℝ) * ∑ ℓ ∈ range k, δ ℓ) := rfl
  rw [h1]
  generalize 1 + (m : ℝ) * ∑ ℓ ∈ range k, δ ℓ = A at hA ⊢
  generalize (m : ℝ) * δ k = c at hc ⊢
  have hd : 1 / A - 1 / (A + c) = c / (A * (A + c)) := by field_simp; ring
  rw [hd]
  refine ⟨by positivity, ?_⟩
  field_simp
  ring

theorem stopLaw_nonneg (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (N : Fin (d + 1)) : 0 ≤ stopLaw m δ d N := by
  unfold stopLaw
  split_ifs
  · linarith [survP_succ_le m δ hδ0 N]
  · linarith [survP_pos m δ hδ0 N]

theorem stopLaw_tail {k : ℕ} (hk : k ≤ d) :
    ∑ N : Fin (d + 1), (if k ≤ (N : ℕ) then stopLaw m δ d N else 0) = survP m δ k := by
  have aux : ∀ n, k ≤ n → n ≤ d → ∑ N ∈ range (n + 1), (if k ≤ N then
      (survP m δ N - if N < d then survP m δ (N + 1) else 0) else 0) =
      survP m δ k - if n < d then survP m δ (n + 1) else 0 := by
    intro n hkn
    induction n, hkn using Nat.le_induction with
    | base =>
      intro _
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun N hN => by
        rw [ite_eq_right_iff]; intro h; have := Finset.mem_range.mp hN; omega)]
      simp
    | succ n hkn ih =>
      intro hn
      have h1 : n < d := by omega
      have h2 : k ≤ n + 1 := by omega
      rw [Finset.sum_range_succ, ih (by omega)]
      simp only [h1, h2, ↓reduceIte]
      ring
  have h := Fin.sum_univ_eq_sum_range (fun N => if k ≤ N then
      (survP m δ N - if N < d then survP m δ (N + 1) else 0) else 0) (d + 1)
  rw [aux d hk le_rfl] at h
  simpa [stopLaw] using h

theorem stopLaw_sum : ∑ N : Fin (d + 1), stopLaw m δ d N = 1 := by
  have h := stopLaw_tail (d := d) m δ (Nat.zero_le d)
  simpa [survP] using h

theorem stopLaw_sum_step {ℓ : ℕ} (hℓ : ℓ < d) (c : ℝ) :
    ∑ N : Fin (d + 1), stopLaw m δ d N *
        (if (N : ℕ) < ℓ then 1 else if (N : ℕ) = ℓ then c else 0) =
      1 - survP m δ ℓ + c * (survP m δ ℓ - survP m δ (ℓ + 1)) := by
  have e : ∀ N : Fin (d + 1), stopLaw m δ d N *
        (if (N : ℕ) < ℓ then 1 else if (N : ℕ) = ℓ then c else 0) =
      stopLaw m δ d N - (if ℓ ≤ (N : ℕ) then stopLaw m δ d N else 0) +
        c * ((if ℓ ≤ (N : ℕ) then stopLaw m δ d N else 0) -
          (if ℓ + 1 ≤ (N : ℕ) then stopLaw m δ d N else 0)) := by
    intro N
    split_ifs <;> first | ring1 | (exfalso; omega)
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    stopLaw_tail m δ (le_of_lt hℓ), stopLaw_tail m δ (Nat.succ_le_of_lt hℓ), stopLaw_sum]

theorem simU_sum (hm : 1 ≤ m) (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ)
    {r : ℕ} (hr : r < d) (ℓ : ℕ) :
    ∑ N : Fin (d + 1), stopLaw m δ d N * simU m δ r ℓ N = 1 ∧
      ∑ N : Fin (d + 1), stopLaw m δ d N * simU m δ r ℓ N ^ 2 =
        1 + if ℓ < r then 1 / (m * δ ℓ) else 0 := by
  by_cases h : r ≤ ℓ
  · have hU : ∀ N : ℕ, simU m δ r ℓ N = 1 := by intro N; simp [simU, h]
    simp [hU, stopLaw_sum, not_lt.mpr h]
  · have hℓr : ℓ < r := by omega
    obtain ⟨hgap, hval⟩ := survP_gap m δ hm hδ0 ℓ (hδ ℓ (by omega))
    have hne := hgap.ne'
    have hU : ∀ N : ℕ, simU m δ r ℓ N = if N < ℓ then 1 else if N = ℓ then
        survP m δ ℓ / (survP m δ ℓ - survP m δ (ℓ + 1)) else 0 := by
      intro N; simp [simU, h]
    have hU2 : ∀ N : ℕ, (if N < ℓ then (1 : ℝ) else if N = ℓ then
        survP m δ ℓ / (survP m δ ℓ - survP m δ (ℓ + 1)) else 0) ^ 2 =
        if N < ℓ then 1 else if N = ℓ then
        (survP m δ ℓ / (survP m δ ℓ - survP m δ (ℓ + 1))) ^ 2 else 0 := by
      intro N; split_ifs <;> simp
    simp only [hU, hU2, stopLaw_sum_step m δ (by omega : ℓ < d), hℓr, ite_true]
    constructor
    · field_simp; ring
    · rw [← hval]; field_simp; ring

theorem simY_sum (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) {r : ℕ} (hr : r < d) (ℓ : ℕ) (hv : ℝ) :
    ∑ N : Fin (d + 1), stopLaw m δ d N * simY m δ r ℓ N hv = (if ℓ = r then hv else 0) ∧
      ∑ N : Fin (d + 1), stopLaw m δ d N * simY m δ r ℓ N hv ^ 2 =
        (if ℓ = r then hv ^ 2 else 0) / survP m δ (r + 1) := by
  by_cases h : ℓ = r
  · subst h
    have hS := (survP_pos m δ hδ0 (ℓ + 1)).ne'
    have e1 : ∀ N : Fin (d + 1), stopLaw m δ d N * simY m δ ℓ ℓ N hv =
        hv / survP m δ (ℓ + 1) * (if ℓ + 1 ≤ (N : ℕ) then stopLaw m δ d N else 0) := by
      intro N; unfold simY; simp only [true_and]
      split_ifs <;> first | ring1 | (exfalso; omega)
    have e2 : ∀ N : Fin (d + 1), stopLaw m δ d N * simY m δ ℓ ℓ N hv ^ 2 =
        (hv / survP m δ (ℓ + 1)) ^ 2 * (if ℓ + 1 ≤ (N : ℕ) then stopLaw m δ d N else 0) := by
      intro N; unfold simY; simp only [true_and]
      split_ifs <;> first | ring1 | (exfalso; omega)
    simp only [e1, e2, ← Finset.mul_sum, stopLaw_tail m δ (Nat.succ_le_of_lt hr), ite_true]
    constructor <;> field_simp
  · simp [simY, h]

theorem simU_mul_simY (r ℓ N : ℕ) (hv : ℝ) :
    simU m δ r ℓ N * simY m δ r ℓ N hv = simY m δ r ℓ N hv := by
  by_cases h : ℓ = r
  · subst h; simp [simU]
  · simp [simY, h]

theorem sum_copy (F : σ → Fin (d + 1) → ℝ) :
    ∑ x : σ × Fin (d + 1), q x.1 * stopLaw m δ d x.2 * F x.1 x.2 =
      ∑ s, q s * ∑ N, stopLaw m δ d N * F s N := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, Finset.mul_sum]

omit [Fintype σ] in
theorem simWeight_nonneg (hq : ∀ s, 0 ≤ q s) (hδ0 : ∀ ℓ, 0 ≤ δ ℓ)
    (ω : Fin m → σ × Fin (d + 1)) : 0 ≤ simWeight q m δ d ω :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (hq _) (stopLaw_nonneg m δ hδ0 _)

theorem simWeight_sum (hq1 : ∑ s, q s = 1) (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) :
    ∑ ω : Fin m → σ × Fin (d + 1), simWeight q m δ d ω = 1 := by
  classical
  have _ := hδ0
  have h1 : ∑ x : σ × Fin (d + 1), q x.1 * stopLaw m δ d x.2 = 1 := by
    have := sum_copy (d := d) q m δ (fun _ _ => 1)
    simp only [mul_one] at this
    rw [this, stopLaw_sum]
    simpa using hq1
  unfold simWeight
  rw [← Fintype.prod_sum (fun (_ : Fin m) (x : σ × Fin (d + 1)) => q x.1 * stopLaw m δ d x.2)]
  simp [h1]

theorem sim_first_moment (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hm : 1 ≤ m)
    (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) {r : ℕ} (hr : r < d)
    (ell : σ → ℕ) (h : σ → ℝ) :
    ∑ ω : Fin m → σ × Fin (d + 1), simWeight q m δ d ω * simH m δ r ell h ω =
      ∑ s, q s * if ell s = r then h s else 0 := by
  have _ := hq
  have hU : ∑ x : σ × Fin (d + 1), q x.1 * stopLaw m δ d x.2 * simU m δ r (ell x.1) x.2 = 1 := by
    rw [sum_copy q m δ (fun s N => simU m δ r (ell s) N)]
    simp only [(simU_sum m δ hm hδ0 hδ hr _).1, mul_one, hq1]
  unfold simWeight simH
  refine (pi_first_moment (fun x : σ × Fin (d + 1) => q x.1 * stopLaw m δ d x.2)
    (fun x => simU m δ r (ell x.1) x.2) (fun x => simY m δ r (ell x.1) x.2 (h x.1)) hU hm).trans ?_
  simp only [simU_mul_simY]
  exact (sum_copy q m δ (fun s N => simY m δ r (ell s) N (h s))).trans
    (Finset.sum_congr rfl fun s _ => by rw [(simY_sum m δ hδ0 hr _ _).1])

theorem sim_second_moment (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) (hm : 1 ≤ m)
    (hδ0 : ∀ ℓ, 0 ≤ δ ℓ) (hδ : ∀ ℓ, ℓ + 1 < d → 0 < δ ℓ) {r : ℕ} (hr : r < d)
    (ell : σ → ℕ) (h : σ → ℝ) :
    ∑ ω : Fin m → σ × Fin (d + 1), simWeight q m δ d ω * simH m δ r ell h ω ^ 2 ≤
      Real.exp (∑ ℓ ∈ Finset.range r, (∑ s, if ell s = ℓ then q s else 0) / δ ℓ) *
        (1 / (m : ℝ) + ∑ ℓ ∈ Finset.range (r + 1), δ ℓ + ∑ s, if ell s = r then q s else 0) *
        ∑ s, q s * if ell s = r then h s ^ 2 else 0 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  -- the exponent
  have hE0 : 0 ≤ ∑ ℓ ∈ Finset.range r, (∑ s, if ell s = ℓ then q s else 0) / δ ℓ :=
    sum_nonneg fun ℓ _ => div_nonneg
      (sum_nonneg fun s _ => by split_ifs <;> [exact hq s; exact le_rfl]) (hδ0 ℓ)
  have hEeq : ∑ s, (if ell s < r then q s / (m * δ (ell s)) else 0) =
      (1 / (m : ℝ)) * ∑ ℓ ∈ Finset.range r, (∑ s, if ell s = ℓ then q s else 0) / δ ℓ := by
    have e : ∀ ℓ, (1 / (m : ℝ)) * ((∑ s, if ell s = ℓ then q s else 0) / δ ℓ) =
        ∑ s, if ell s = ℓ then q s / (m * δ ℓ) else 0 := by
      intro ℓ
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs
      · field_simp
      · simp
    rw [Finset.mul_sum]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  generalize hEdef : ∑ ℓ ∈ Finset.range r, (∑ s, if ell s = ℓ then q s else 0) / δ ℓ = E
    at hE0 hEeq ⊢
  -- second moment of `U`
  have hu : ∑ x : σ × Fin (d + 1), q x.1 * stopLaw m δ d x.2 * simU m δ r (ell x.1) x.2 ^ 2 =
      1 + (1 / (m : ℝ)) * E := by
    rw [sum_copy q m δ (fun s N => simU m δ r (ell s) N ^ 2)]
    simp only [(simU_sum m δ hm hδ0 hδ hr _).2, mul_add, mul_one, Finset.sum_add_distrib, hq1]
    rw [← hEeq]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · field_simp
    · simp
  have hu1 : 1 ≤ 1 + (1 / (m : ℝ)) * E := by
    have : 0 ≤ (1 / (m : ℝ)) * E := mul_nonneg (by positivity) hE0
    linarith
  have hS := survP_pos m δ hδ0 (r + 1)
  -- moments of `Y`
  have hA2 : ∑ x : σ × Fin (d + 1), q x.1 * stopLaw m δ d x.2 *
      (simU m δ r (ell x.1) x.2 ^ 2 * simY m δ r (ell x.1) x.2 (h x.1) ^ 2) =
      (∑ s, q s * if ell s = r then h s ^ 2 else 0) / survP m δ (r + 1) := by
    have e : ∀ x : σ × Fin (d + 1),
        simU m δ r (ell x.1) x.2 ^ 2 * simY m δ r (ell x.1) x.2 (h x.1) ^ 2 =
          simY m δ r (ell x.1) x.2 (h x.1) ^ 2 := by
      intro x; rw [← mul_pow, simU_mul_simY]
    simp only [e]
    rw [sum_copy q m δ (fun s N => simY m δ r (ell s) N (h s) ^ 2), Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [(simY_sum m δ hδ0 hr _ _).2, mul_div_assoc]
  have hA1 : ∑ x : σ × Fin (d + 1), q x.1 * stopLaw m δ d x.2 *
      (simU m δ r (ell x.1) x.2 ^ 2 * simY m δ r (ell x.1) x.2 (h x.1)) =
      ∑ s, q s * if ell s = r then h s else 0 := by
    have e : ∀ x : σ × Fin (d + 1),
        simU m δ r (ell x.1) x.2 ^ 2 * simY m δ r (ell x.1) x.2 (h x.1) =
          simY m δ r (ell x.1) x.2 (h x.1) := by
      intro x; rw [sq, mul_assoc, simU_mul_simY, simU_mul_simY]
    simp only [e]
    exact (sum_copy q m δ (fun s N => simY m δ r (ell s) N (h s))).trans
      (Finset.sum_congr rfl fun s _ => by rw [(simY_sum m δ hδ0 hr _ _).1])
  -- Cauchy–Schwarz over the seeds
  have hCS : (∑ s, q s * if ell s = r then h s else 0) ^ 2 ≤
      (∑ s, if ell s = r then q s else 0) * ∑ s, q s * if ell s = r then h s ^ 2 else 0 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun s _ => ?_) (fun s _ => ?_)
      (fun s _ => ?_)
    · split_ifs <;> [exact hq s; exact le_rfl]
    · exact mul_nonneg (hq s) (by split_ifs <;> positivity)
    · split_ifs <;> [exact le_of_eq (by ring); exact le_of_eq (by ring)]
  have hV0 : 0 ≤ ∑ s, q s * if ell s = r then h s ^ 2 else 0 :=
    sum_nonneg fun s _ => mul_nonneg (hq s) (by split_ifs <;> positivity)
  have hmain := pi_second_moment (fun x : σ × Fin (d + 1) => q x.1 * stopLaw m δ d x.2)
    (fun x => simU m δ r (ell x.1) x.2) (fun x => simY m δ r (ell x.1) x.2 (h x.1))
    (fun x => mul_nonneg (hq _) (stopLaw_nonneg m δ hδ0 _)) hu hu1 hm
  simp only [hA2, hA1] at hmain
  unfold simWeight simH
  refine hmain.trans ?_
  have hexp : (m : ℝ) * (1 + 1 / (m : ℝ) * E - 1) = E := by field_simp; ring
  rw [hexp]
  have hSinv : 1 / (m : ℝ) + ∑ ℓ ∈ Finset.range (r + 1), δ ℓ =
      1 / survP m δ (r + 1) / m := by
    unfold survP; field_simp
  rw [mul_assoc, hSinv]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  generalize (∑ s, q s * if ell s = r then h s ^ 2 else 0) = V0 at hCS hV0 ⊢
  have : V0 / survP m δ (r + 1) / m = 1 / survP m δ (r + 1) / m * V0 := by ring
  rw [add_mul, ← this]
  linarith

end Concrete

end AdaptiveSearch
