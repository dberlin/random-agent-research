module

public import Bonami
public import PathMaximum

/-!
# Theorem 8: the normalized cylinder polynomials and the maximum over a mask family

`fiberZ` (FiberWeight) is a multilinear polynomial in the table signs of degree at most
the number of free rows. For a finite family of such polynomials with squared `L²`
norms at most `K`, the expected maximum of the squares is bounded through the `2k`-th
moments and Bonami's inequality:
`E_g max_ω Z_ω(g)² ≤ e^{B'} (2k-1)^m K` whenever the family has at most `e^{B' k}` members.
The maximum is represented by `(∑_ω Z_ω^{2k})^{1/k}`, which dominates every `Z_ω²`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

variable {I A U : Type*} [Fintype A]

theorem fiberQ_eq_sum (C : Finset (I → A)) (R : Finset I) (U₀ : (I → A) → U) (u : U)
    (g : A → Bool) :
    fiberQ C R U₀ u g = ∑ T, fiberCoeff C R U₀ u T * fiberCharacter T g := by
  simp only [fiberCoeff, expect_mul, ← expect_sum_comm, fiberQ]
  refine expect_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, one_mul, Fintype.sum_ite_eq]

theorem fiberOdd_card_le (R : Finset I) (x : I → A) : (fiberOdd R x).card ≤ R.card := by
  refine le_trans (card_le_card (t := R.image x) ?_) card_image_le
  intro a ha
  simp only [fiberOdd, mem_filter, mem_univ, true_and] at ha
  simp only [mem_image]
  by_contra h
  simp only [not_exists, not_and] at h
  have : (∑ i ∈ R, if x i = a then 1 else 0 : ℕ) = 0 :=
    sum_eq_zero fun i hi => by simp [h i hi]
  rw [this] at ha
  exact (Nat.not_odd_zero) ha

theorem fiberCoeff_degree (C : Finset (I → A)) (R : Finset I) (U₀ : (I → A) → U) (u : U)
    (T : Finset A) (hT : R.card < T.card) : fiberCoeff C R U₀ u T = 0 := by
  unfold fiberCoeff
  refine expect_eq_zero fun x _ => ?_
  have : fiberOdd R x ≠ T := fun e => by
    have := fiberOdd_card_le R x
    rw [e] at this
    omega
  simp [this]

/-- Coefficients of the normalized polynomial `fiberZ`. -/
def zCoeff (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ) (U₀ : (I → A) → U) (u : U)
    (T : Finset A) : ℝ :=
  fiberCoeff C R U₀ u T / Real.sqrt (fiberWeight C W U₀ u)

theorem fiberZ_eq_sum (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (U₀ : (I → A) → U) (u : U) (g : A → Bool) :
    fiberZ C R W U₀ u g = ∑ T, zCoeff C R W U₀ u T * fiberCharacter T g := by
  rw [fiberZ, fiberQ_eq_sum, sum_div]
  refine sum_congr rfl fun T _ => ?_
  rw [zCoeff]
  ring

theorem zCoeff_degree (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (U₀ : (I → A) → U) (u : U) (T : Finset A) (hT : R.card < T.card) :
    zCoeff C R W U₀ u T = 0 := by
  rw [zCoeff, fiberCoeff_degree C R U₀ u T hT, zero_div]

theorem zCoeff_sq_sum (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (U₀ : (I → A) → U) (u : U) :
    ∑ T, zCoeff C R W U₀ u T ^ 2 = 𝔼 g, fiberZ C R W U₀ u g ^ 2 := by
  rw [← fiberCharacter_parseval]
  exact (expect_congr rfl fun g _ => by rw [fiberZ_eq_sum]).symm

theorem zCoeff_sq_sum_le (C : Finset (I → A)) (R : Finset I) (W : (I → A) → ℝ)
    (hW : ∀ x, 0 < W x) (U₀ : (I → A) → U) (u : U) {K : ℝ}
    (hAtom : ∀ T, fiberAtom C R W T ≤ K) :
    ∑ T, zCoeff C R W U₀ u T ^ 2 ≤ K := by
  rw [zCoeff_sq_sum]
  exact weightedFiber_normalized_le C R W hW U₀ u hAtom

/-! ### Jensen for powers of a uniform average -/

theorem expect_pow_le {X : Type*} [Fintype X] [Nonempty X] (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (n : ℕ) : (𝔼 x, f x) ^ (n + 1) ≤ 𝔼 x, f x ^ (n + 1) := by
  have h := pow_sum_div_card_le_sum_pow (s := (univ : Finset X)) (fun i _ => hf i) n
  have hN : (0 : ℝ) < (univ : Finset X).card := by
    exact_mod_cast card_pos.mpr univ_nonempty
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, div_pow, pow_succ (((univ : Finset X).card : ℝ)) n, ← div_div]
  exact div_le_div_of_nonneg_right h hN.le

/-! ### The maximum over a family of low-degree polynomials -/

/-- A polynomial in the table signs given by coefficients. -/
def poly (c : Finset A → ℝ) (g : A → Bool) : ℝ := ∑ T, c T * fiberCharacter T g

/-- The `k`-th root of the sum of `2k`-th powers: dominates every square. -/
def famMax {ι : Type*} (F : Finset ι) (c : ι → Finset A → ℝ) (k : ℕ) (g : A → Bool) : ℝ :=
  (∑ ω ∈ F, poly (c ω) g ^ (2 * k)) ^ (1 / (k : ℝ))

theorem famMax_nonneg {ι : Type*} (F : Finset ι) (c : ι → Finset A → ℝ) (k : ℕ)
    (g : A → Bool) : 0 ≤ famMax F c k g :=
  rpow_nonneg (sum_nonneg fun ω _ => by rw [pow_mul]; positivity) _

theorem famMax_pow {ι : Type*} (F : Finset ι) (c : ι → Finset A → ℝ) {k : ℕ} (hk : k ≠ 0)
    (g : A → Bool) : famMax F c k g ^ k = ∑ ω ∈ F, poly (c ω) g ^ (2 * k) := by
  unfold famMax
  rw [← rpow_natCast, ← rpow_mul (sum_nonneg fun ω _ => by rw [pow_mul]; positivity)]
  rw [one_div_mul_cancel (by exact_mod_cast hk), rpow_one]

theorem sq_le_famMax {ι : Type*} (F : Finset ι) (c : ι → Finset A → ℝ) {k : ℕ} (hk : k ≠ 0)
    {ω : ι} (hω : ω ∈ F) (g : A → Bool) : poly (c ω) g ^ 2 ≤ famMax F c k g := by
  rw [← pow_le_pow_iff_left₀ (sq_nonneg _) (famMax_nonneg F c k g) hk, famMax_pow F c hk,
    ← pow_mul]
  exact single_le_sum (f := fun ω => poly (c ω) g ^ (2 * k))
    (fun ω _ => by rw [pow_mul]; positivity) hω

/-- **Expected maximum.** Degree at most `m`, squared norms at most `K`, at most
`exp (B' k)` members: `E max_ω Z_ω² ≤ e^{B'} (2k - 1)^m K`. -/
theorem expect_famMax_le {ι : Type*} (F : Finset ι) (c : ι → Finset A → ℝ) (m k : ℕ)
    (hk : 1 ≤ k) (K B' : ℝ) (hK0 : 0 ≤ K)
    (hdeg : ∀ ω ∈ F, ∀ T : Finset A, m < T.card → c ω T = 0)
    (hK : ∀ ω ∈ F, ∑ T, c ω T ^ 2 ≤ K) (hF : (F.card : ℝ) ≤ exp (B' * k)) :
    𝔼 g, famMax F c k g ≤ exp B' * (2 * k - 1) ^ m * K := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hk0 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hb : ∀ ω ∈ F, 𝔼 g, poly (c ω) g ^ (2 * (n + 1)) ≤
      ((2 * ((n + 1 : ℕ) : ℝ) - 1) ^ m * K) ^ (n + 1) := by
    intro ω hω
    have h := bonami_even (c ω) (k := m) (fun T hT => hdeg ω hω T hT)
      (p := 2 * (n + 1)) (even_two_mul _) (by omega)
    rw [tableMean_eq_expect, Nat.mul_div_cancel_left _ (by norm_num)] at h
    refine h.trans (pow_le_pow_left₀ (mul_nonneg (pow_nonneg (by push_cast; linarith) _)
      (sum_nonneg fun _ _ => sq_nonneg _)) ?_ _)
    have e : ((2 * (n + 1) : ℕ) : ℝ) - 1 = 2 * ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (hK ω hω) (pow_nonneg (by push_cast; linarith) _)
  have hbase : 0 ≤ (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ m * K :=
    mul_nonneg (pow_nonneg (by push_cast; linarith) _) hK0
  have hJ := expect_pow_le (famMax F c (n + 1)) (famMax_nonneg F c (n + 1)) n
  have hV : 𝔼 g, famMax F c (n + 1) g ^ (n + 1) ≤
      (exp B' * (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ m * K) ^ (n + 1) := by
    simp only [famMax_pow F c hk0]
    rw [expect_sum_comm]
    calc ∑ ω ∈ F, 𝔼 g, poly (c ω) g ^ (2 * (n + 1))
        ≤ ∑ _ω ∈ F, ((2 * ((n + 1 : ℕ) : ℝ) - 1) ^ m * K) ^ (n + 1) := sum_le_sum hb
      _ = F.card * ((2 * ((n + 1 : ℕ) : ℝ) - 1) ^ m * K) ^ (n + 1) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ exp (B' * ((n + 1 : ℕ) : ℝ)) * ((2 * ((n + 1 : ℕ) : ℝ) - 1) ^ m * K) ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hF (pow_nonneg hbase _)
      _ = _ := by
        rw [show exp (B' * ((n + 1 : ℕ) : ℝ)) = exp B' ^ (n + 1) by
          rw [← exp_nat_mul]; ring_nf]
        ring
  refine (pow_le_pow_iff_left₀ (expect_nonneg fun g _ => famMax_nonneg F c (n + 1) g)
    (by rw [mul_assoc]; exact mul_nonneg (exp_pos _).le hbase) hk0).mp (hJ.trans hV)

end

end ReadPrice

end SelectiveLookup
