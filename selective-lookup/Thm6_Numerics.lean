module

public import Theorem6Statement

/-!
# Theorem 6: the parameter regimes

`theorem6Regime : Theorem6Regime` (the last sentence of Theorem 6) and
`theorem6Scope : Theorem6Scope` (the pruning scales of "Scope of the
obstruction"). Pure real arithmetic.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset

noncomputable section

namespace Thm6

/-- Polynomials are eventually below exponentials. -/
theorem ev_pow (K c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ b ≥ N, K * (b : ℝ) ^ 3 ≤ (2 : ℝ) ^ (c * (b : ℝ)) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop 3 (mul_pos hc (Real.log_pos one_lt_two))).bound
    (show 0 < 1 / (|K| + 1) by positivity)
  have h' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h'
  refine ⟨N, fun b hb => ?_⟩
  have h1 := hN b hb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  have e : (2 : ℝ) ^ (c * (b : ℝ)) = Real.exp (c * Real.log 2 * b) := by
    rw [Real.rpow_def_of_pos two_pos]
    ring_nf
  rw [e]
  have hb3 : 0 ≤ (b : ℝ) ^ 3 := by positivity
  have hK : K ≤ |K| + 1 := (le_abs_self K).trans (by linarith)
  have hK0 : 0 < |K| + 1 := by positivity
  calc K * (b : ℝ) ^ 3 ≤ (|K| + 1) * (b : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hK hb3
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * Real.exp (c * Real.log 2 * b)) :=
      mul_le_mul_of_nonneg_left h1 hK0.le
    _ = Real.exp (c * Real.log 2 * b) := by field_simp

/-- `b^0.95` is eventually above any constant. -/
theorem ev_rpow (K : ℝ) : ∃ N : ℕ, ∀ b ≥ N, K ≤ (b : ℝ) ^ (0.95 : ℝ) := by
  refine ⟨⌈K ^ 2⌉₊ + 1, fun b hb => ?_⟩
  have hb1 : (1 : ℝ) ≤ b := by
    have : 1 ≤ b := le_trans (Nat.le_add_left 1 _) hb
    exact_mod_cast this
  have hbK : K ^ 2 ≤ b := by
    have h1 : K ^ 2 ≤ ⌈K ^ 2⌉₊ := Nat.le_ceil _
    have h2 : ((⌈K ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hb
    push_cast at h2
    linarith
  have h1 : K ≤ Real.sqrt b := by
    refine (le_abs_self K).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hbK
  have h2 : Real.sqrt b ≤ (b : ℝ) ^ (0.95 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
  exact h1.trans h2

/-- The real number whose floor is `d₁`. -/
def D1 (k b : ℕ) : ℝ :=
  ((1 / 10000 : ℝ) * 2 ^ b * (b : ℝ) ^ (0.95 : ℝ)) ^ ((1 : ℝ) / k)

theorem D1_nonneg (k b : ℕ) : 0 ≤ D1 k b :=
  Real.rpow_nonneg (by have := Real.rpow_nonneg (Nat.cast_nonneg b) (0.95 : ℝ); positivity) _

theorem d1_le (k b : ℕ) : (d1 k b : ℝ) ≤ D1 k b := Nat.floor_le (D1_nonneg k b)

theorem lt_d1 (k b : ℕ) : D1 k b - 1 < d1 k b := by
  have := Nat.lt_floor_add_one (D1 k b)
  unfold d1
  unfold D1 at this ⊢
  linarith

theorem two_pow_rpow (k b : ℕ) : ((2 : ℝ) ^ b) ^ ((1 : ℝ) / k) = (2 : ℝ) ^ ((b : ℝ) / k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_one_div]

theorem x0_bounds (k b : ℕ) :
    (2 : ℝ) ^ ((b : ℝ) / k) ≤ x0 k b ∧ x0 k b ≤ k.factorial * (2 : ℝ) ^ ((b : ℝ) / k) := by
  have hf : (1 : ℝ) ≤ k.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hk1 : (1 : ℝ) / k ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [div_le_one (by exact_mod_cast hk)]
      exact_mod_cast hk
  unfold x0
  rw [Real.mul_rpow (by positivity) (by positivity), two_pow_rpow]
  have hp : (0 : ℝ) < (2 : ℝ) ^ ((b : ℝ) / k) := Real.rpow_pos_of_pos two_pos _
  constructor
  · exact le_mul_of_one_le_left hp.le (Real.one_le_rpow hf hk0)
  · have := Real.rpow_le_rpow_of_exponent_le hf hk1
    rw [Real.rpow_one] at this
    exact mul_le_mul_of_nonneg_right this hp.le

theorem D1_eq (k b : ℕ) :
    D1 k b = ((1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ)) ^ ((1 : ℝ) / k) * (2 : ℝ) ^ ((b : ℝ) / k) := by
  unfold D1
  have hb : (0 : ℝ) ≤ (b : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg b) _
  rw [show (1 / 10000 : ℝ) * 2 ^ b * (b : ℝ) ^ (0.95 : ℝ) =
      ((1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ)) * 2 ^ b by ring,
    Real.mul_rpow (by positivity) (by positivity), two_pow_rpow]

theorem D1_le (k b : ℕ) (hb : 1 ≤ b) : D1 k b ≤ b * (2 : ℝ) ^ ((b : ℝ) / k) := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbp : (0 : ℝ) ≤ (b : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg b) _
  have h1 : (b : ℝ) ^ (0.95 : ℝ) ≤ b := by
    have := Real.rpow_le_rpow_of_exponent_le hb1 (show (0.95 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have hk0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hk1 : (1 : ℝ) / k ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [div_le_one (by exact_mod_cast hk)]
      exact_mod_cast hk
  have h2 : ((1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ)) ^ ((1 : ℝ) / k) ≤ b := by
    calc ((1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ)) ^ ((1 : ℝ) / k) ≤ (b : ℝ) ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow (by positivity) (by linarith) hk0
      _ ≤ (b : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hk1
      _ = b := Real.rpow_one _
  rw [D1_eq]
  exact mul_le_mul_of_nonneg_right h2 (Real.rpow_pos_of_pos two_pos _).le

theorem D1_ge (k b : ℕ) (hk : 1 ≤ k)
    (h : (4 * (k.factorial : ℝ)) ^ k ≤ (1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ)) :
    4 * (k.factorial : ℝ) * (2 : ℝ) ^ ((b : ℝ) / k) ≤ D1 k b := by
  have hk0 : (0 : ℝ) ≤ 1 / k := by positivity
  have h1 : 4 * (k.factorial : ℝ) ≤
      ((1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ)) ^ ((1 : ℝ) / k) := by
    have e : ((4 * (k.factorial : ℝ)) ^ k) ^ ((1 : ℝ) / k) = 4 * (k.factorial : ℝ) := by
      rw [one_div]
      exact Real.pow_rpow_inv_natCast (by positivity) (by omega)
    rw [← e]
    exact Real.rpow_le_rpow (by positivity) h hk0
  rw [D1_eq]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos two_pos _).le

/-- The facts about `x₀` and `d₁` shared by both regimes. -/
theorem core (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b) (Bk : ℝ) (hBk : 0 < Bk)
    (h2 : (4 * (k.factorial : ℝ)) ^ k ≤ (1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ))
    (h3 : 2 * Bk * b + 1 ≤ (2 : ℝ) ^ ((b : ℝ) / k)) :
    x0 k b + Bk * ell k b ≤ d1 k b ∧ 2 * x0 k b ≤ d1 k b ∧
      (d1 k b : ℝ) ≤ b * (2 : ℝ) ^ ((b : ℝ) / k) ∧ 4 ≤ D1 k b := by
  obtain ⟨hx1, hx2⟩ := x0_bounds k b
  have hD := D1_ge k b hk h2
  have hd := lt_d1 k b
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hbB : 0 ≤ Bk * b := by positivity
  have hD4 : 4 * x0 k b ≤ D1 k b := by
    have : 4 * x0 k b ≤ 4 * ((k.factorial : ℝ) * (2 : ℝ) ^ ((b : ℝ) / k)) := by linarith
    linarith
  have hell : ell k b ≤ b := by
    unfold ell
    split_ifs
    · exact le_rfl
    · exact hb1
  have hBell : Bk * ell k b ≤ Bk * b := mul_le_mul_of_nonneg_left hell hBk.le
  refine ⟨by linarith, by linarith, (d1_le k b).trans (D1_le k b hb), by linarith⟩

theorem tau_le (k b a h : ℕ) (ck : ℝ) (hck : 0 < ck) (hd : dStar k b a h = d1 k b)
    (hx : 2 * x0 k b ≤ d1 k b) :
    tau k b a h ck ≤ (2 : ℝ) ^ (-(ck / 2 * d1 k b)) := by
  unfold tau
  rw [hd]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have : ck / 2 * d1 k b ≤ ck * (d1 k b - x0 k b) := by nlinarith
  linarith

/-- `H ≥ 2 b 2^(b/k)` once `3 b³ ≤ 2^(b/2)`. -/
theorem capH_ge (k b : ℕ) (hk : 2 ≤ k) (hb : 1 ≤ b)
    (h : 3 * (b : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (b : ℝ))) :
    2 * (b : ℝ) * (2 : ℝ) ^ ((b : ℝ) / k) ≤ capH b := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set E : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ) * (b : ℝ)) with hE
  have hE2 : (2 : ℝ) ^ b = E * E := by
    rw [hE, ← Real.rpow_add two_pos, ← Real.rpow_natCast]
    congr 1
    ring
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hle : (2 : ℝ) ^ ((b : ℝ) / k) ≤ E := by
    rw [hE]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hb3 : (1 : ℝ) ≤ (b : ℝ) ^ 3 := one_le_pow₀ hb1
  have hE3 : 3 ≤ E := by linarith
  have hsq : Real.sqrt b ≤ b := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hsq0 : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by linarith)
  have hfl : (2 : ℝ) ^ b / Real.sqrt b - 1 < capH b := by
    unfold capH
    exact Nat.sub_one_lt_floor _
  have hdiv : (2 : ℝ) ^ b / b ≤ (2 : ℝ) ^ b / Real.sqrt b :=
    div_le_div_of_nonneg_left (by positivity) hsq0 hsq
  have hmain : 2 * (b : ℝ) * E + 1 ≤ (2 : ℝ) ^ b / b := by
    rw [le_div_iff₀ (by linarith), hE2]
    have h1 : E * (3 * (b : ℝ) ^ 3) ≤ E * E := mul_le_mul_of_nonneg_left h (by linarith)
    have h2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 3 := by nlinarith
    have h3 : (b : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith
    nlinarith
  have : 2 * (b : ℝ) * (2 : ℝ) ^ ((b : ℝ) / k) ≤ 2 * (b : ℝ) * E :=
    mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

/-- `D₁ = √M b^0.475 / 100` for `k = 2` (the inequality needed). -/
theorem D1_two_ge (b : ℕ) :
    Real.sqrt (2 ^ b) * (b : ℝ) ^ (0.475 : ℝ) / 100 ≤ D1 2 b := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have e : ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  have he : (0.475 : ℝ) * ((2 : ℕ) : ℝ) = 0.95 := by norm_num
  have hp : ((b : ℝ) ^ (0.475 : ℝ)) ^ 2 = (b : ℝ) ^ (0.95 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0, he]
  have hs : Real.sqrt (2 ^ b) ^ 2 = (2 : ℝ) ^ b := Real.sq_sqrt (by positivity)
  have hsq : (Real.sqrt (2 ^ b) * (b : ℝ) ^ (0.475 : ℝ) / 100) ^ 2 =
      1 / 10000 * 2 ^ b * (b : ℝ) ^ (0.95 : ℝ) := by
    rw [div_pow, mul_pow, hp, hs]
    ring
  unfold D1
  rw [e, ← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  rw [hsq]

end Thm6

open Thm6

/-- **Theorem 6, last sentence.** -/
theorem theorem6Regime : Theorem6Regime := by
  intro k hk Bk hBk ck hck ε hε _ hεk
  obtain ⟨N2, hN2⟩ := ev_rpow (10000 * (4 * (k.factorial : ℝ)) ^ k)
  obtain ⟨N3, hN3⟩ := ev_pow (2 * Bk + 1) (1 / k) (by positivity)
  obtain ⟨N4, hN4⟩ := ev_pow 2 (ε - 1 / k) (by linarith)
  obtain ⟨N5, hN5⟩ := ev_pow 3 (1 / 2) (by norm_num)
  refine ⟨ck / 2, by positivity, max 1 (max N2 (max N3 (max N4 N5))), ?_⟩
  intro b hb a h ha hh
  have hb1 : 1 ≤ b := le_trans (le_max_left _ _) hb
  have hbN2 : N2 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hbN3 : N3 ≤ b :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hb
  have hbN4 : N4 ≤ b := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hb
  have hbN5 : N5 ≤ b := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hb
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb3 : (b : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith [sq_nonneg ((b : ℝ) - 1), sq_nonneg (b : ℝ)]
  set E : ℝ := (2 : ℝ) ^ ((b : ℝ) / k) with hE
  have hEpos : 0 < E := Real.rpow_pos_of_pos two_pos _
  have h2 : (4 * (k.factorial : ℝ)) ^ k ≤ (1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ) := by
    have := hN2 b hbN2
    linarith
  have h3 : 2 * Bk * b + 1 ≤ E := by
    have := hN3 b hbN3
    rw [one_div_mul_eq_div] at this
    have h' : 2 * Bk * b + 1 ≤ (2 * Bk + 1) * (b : ℝ) ^ 3 := by nlinarith
    exact h'.trans this
  obtain ⟨c1, c2, c3, -⟩ := core k b (by omega) hb1 Bk hBk h2 h3
  have h4 : 2 * (b : ℝ) * E ≤ ((2 : ℝ) ^ b) ^ ε := by
    have e : ((2 : ℝ) ^ b) ^ ε = E * (2 : ℝ) ^ ((ε - 1 / k) * (b : ℝ)) := by
      rw [hE, ← Real.rpow_add two_pos, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1
      ring
    rw [e]
    have := hN4 b hbN4
    have h' : 2 * (b : ℝ) ≤ (2 : ℝ) ^ ((ε - 1 / k) * (b : ℝ)) := by linarith
    nlinarith
  have h5 : 2 * (b : ℝ) * E ≤ capH b := capH_ge k b hk hb1 (hN5 b hbN5)
  have hm : 2 * (b : ℝ) * E ≤ (mOf b a : ℝ) := by
    unfold mOf
    rcases min_choice a (capH b) with hc | hc
    · rw [hc]; exact h4.trans ha
    · rw [hc]; exact h5
  have hd : dStar k b a h = d1 k b := by
    unfold dStar
    apply min_eq_right
    linarith
  exact ⟨by rw [hd]; exact c1, tau_le k b a h ck hck hd c2⟩

set_option maxHeartbeats 1600000 in
/-- **The pruning scales.** -/
theorem theorem6Scope : Theorem6Scope := by
  intro Bk hBk ck hck β hβ0 hβ Ch hCh
  set γ : ℝ := 1 - 2 * β with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγ1 : γ ≤ 1 := by rw [hγ]; linarith
  obtain ⟨N2, hN2⟩ := ev_rpow (10000 * (4 * ((2 : ℕ).factorial : ℝ)) ^ 2)
  obtain ⟨N3, hN3⟩ := ev_pow (2 * Bk + 1) (1 / 2) (by norm_num)
  obtain ⟨N6, hN6⟩ := ev_pow (64 / γ) (15 / 32) (by norm_num)
  refine ⟨ck / 400, by positivity, max 16 (max N2 (max N3 (max N6 ⌈256 * Ch / γ⌉₊))), ?_⟩
  intro b hb r hr1 hr2 a h ha hh
  have hb16 : 16 ≤ b := le_trans (le_max_left _ _) hb
  have hbN2 : N2 ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hb
  have hbN3 : N3 ≤ b :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hb
  have hbN6 : N6 ≤ b := le_trans (le_trans (le_trans (le_trans (le_max_left _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hb
  have hbN7 : ⌈256 * Ch / γ⌉₊ ≤ b := le_trans (le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) hb
  have hb1 : 1 ≤ b := by omega
  have hbr : (16 : ℝ) ≤ b := by exact_mod_cast hb16
  have hb3 : (b : ℝ) ≤ (b : ℝ) ^ 3 := by nlinarith [sq_nonneg ((b : ℝ) - 1), sq_nonneg (b : ℝ)]
  set E : ℝ := (2 : ℝ) ^ ((b : ℝ) / (2 : ℕ)) with hE
  have hEpos : 0 < E := Real.rpow_pos_of_pos two_pos _
  have h2 : (4 * ((2 : ℕ).factorial : ℝ)) ^ 2 ≤ (1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ) := by
    have := hN2 b hbN2
    linarith
  have h3 : 2 * Bk * b + 1 ≤ E := by
    have := hN3 b hbN3
    rw [one_div_mul_eq_div] at this
    have h' : 2 * Bk * b + 1 ≤ (2 * Bk + 1) * (b : ℝ) ^ 3 := by nlinarith
    rw [hE]
    push_cast
    exact h'.trans this
  obtain ⟨c1, c2, c3, c4⟩ := core 2 b (by omega) hb1 Bk hBk h2 h3
  -- the block count
  have hrb : r ≤ b := by
    have : (r : ℝ) ≤ b := by linarith
    exact_mod_cast this
  set K : ℝ := (2 : ℝ) ^ (b - r) with hK
  have hKpos : 0 < K := by positivity
  have hKr : K * (2 : ℝ) ^ r = (2 : ℝ) ^ b := by
    rw [hK, ← pow_add, Nat.sub_add_cancel hrb]
  have hbpos : (0 : ℝ) < b := by linarith
  have h2r : (b : ℝ) ^ 20 ≤ (2 : ℝ) ^ r := by
    have e1 : (2 : ℝ) ^ (Real.logb 2 b * (20 : ℕ)) = (b : ℝ) ^ 20 := by
      rw [Real.rpow_mul zero_le_two, Real.rpow_natCast,
        Real.rpow_logb two_pos (by norm_num) hbpos]
    rw [← e1, ← Real.rpow_natCast 2 r]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    push_cast
    linarith
  have hKlow : 64 / γ * E ≤ K := by
    have e : K = (2 : ℝ) ^ (((b - r : ℕ) : ℝ)) := by rw [hK, Real.rpow_natCast]
    have hcast : ((b - r : ℕ) : ℝ) = (b : ℝ) - r := by rw [Nat.cast_sub hrb]
    have h6 := hN6 b hbN6
    have h6' : 64 / γ ≤ (2 : ℝ) ^ ((15 / 32 : ℝ) * (b : ℝ)) := by
      have : 64 / γ * (b : ℝ) ≤ 64 / γ * (b : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hb3 (by positivity)
      have h64 : 0 < 64 / γ := by positivity
      nlinarith
    have hsplit : (2 : ℝ) ^ ((15 / 32 : ℝ) * (b : ℝ)) * E ≤ K := by
      rw [e, hE, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [hcast]
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_right h6' hEpos.le).trans hsplit
  have hγK : 64 * E ≤ γ * K := by
    have := mul_le_mul_of_nonneg_left hKlow hγ0.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ0.ne'] at this
  have hE1 : 1 ≤ E := by linarith [mul_nonneg hBk.le hbpos.le]
  -- the number of free bits
  have hA1 : ((⌊γ * K⌋₊ : ℕ) : ℝ) ≤ γ * K := Nat.floor_le (by positivity)
  have hA2 : γ * K - 1 < (⌊γ * K⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hQ1 : ((b / 8 : ℕ) : ℝ) ≤ (b : ℝ) / 8 := by
    have : 8 * (b / 8) ≤ b := Nat.mul_div_le b 8
    have h' : (8 : ℝ) * ((b / 8 : ℕ) : ℝ) ≤ b := by exact_mod_cast this
    linarith
  have hQ2 : (b : ℝ) / 16 ≤ ((b / 8 : ℕ) : ℝ) := by
    have : b ≤ 16 * (b / 8) := by omega
    have h' : (b : ℝ) ≤ 16 * ((b / 8 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hQ0 : (0 : ℝ) ≤ ((b / 8 : ℕ) : ℝ) := by positivity
  have hae : (a : ℝ) = (⌊γ * K⌋₊ : ℝ) * ((b / 8 : ℕ) : ℝ) := by
    rw [ha]
    push_cast
    rfl
  have haup : (a : ℝ) ≤ K * b / 8 := by
    rw [hae]
    have : (⌊γ * K⌋₊ : ℝ) ≤ K := hA1.trans (by nlinarith)
    have h0 : (0 : ℝ) ≤ (⌊γ * K⌋₊ : ℝ) := by positivity
    nlinarith
  have halow : γ * K * b / 32 ≤ a := by
    rw [hae]
    have hg2 : 2 ≤ γ * K := by linarith
    have h0 : γ * K / 2 ≤ (⌊γ * K⌋₊ : ℝ) := by linarith
    have h00 : 0 ≤ γ * K / 2 := by positivity
    calc γ * K * b / 32 = γ * K / 2 * (b / 16) := by ring
      _ ≤ (⌊γ * K⌋₊ : ℝ) * ((b / 8 : ℕ) : ℝ) :=
        mul_le_mul h0 hQ2 (by positivity) (by positivity)
  -- the probes
  have hlog : Real.logb 2 b ≤ b := by
    have h1 : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    have h2 := Real.logb_le_logb_of_le one_lt_two hbpos h1
    rwa [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)] at h2
  have hb4 : (0 : ℝ) < (b : ℝ) ^ 4 := by positivity
  have hh' : (h : ℝ) * (b : ℝ) ^ 3 ≤ Ch * K := by
    rw [le_div_iff₀ hb4] at hh
    have h1 : Ch * K * Real.logb 2 b ≤ Ch * K * b :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have h2 : (h : ℝ) * (b : ℝ) ^ 3 * b ≤ Ch * K * b := by
      calc (h : ℝ) * (b : ℝ) ^ 3 * b = h * (b : ℝ) ^ 4 := by ring
        _ ≤ Ch * K * Real.logb 2 b := hh
        _ ≤ Ch * K * b := h1
    exact le_of_mul_le_mul_right h2 hbpos
  have hbCh : 256 * Ch ≤ γ * b := by
    have h1 : 256 * Ch / γ ≤ ⌈256 * Ch / γ⌉₊ := Nat.le_ceil _
    have h2 : ((⌈256 * Ch / γ⌉₊ : ℕ) : ℝ) ≤ b := by exact_mod_cast hbN7
    have h3 : 256 * Ch / γ ≤ b := h1.trans h2
    rw [div_le_iff₀ hγ0] at h3
    linarith
  have h4h : 4 * (h : ℝ) ≤ γ * K * b / 64 := by
    have hb3pos : (0 : ℝ) < (b : ℝ) ^ 3 := by positivity
    have hh0 : (0 : ℝ) ≤ h := by positivity
    have h1 : 4 * (h : ℝ) * (b : ℝ) ^ 3 ≤ γ * K * b / 64 * (b : ℝ) ^ 3 := by
      have ha' : 256 * Ch * K ≤ γ * b * K := mul_le_mul_of_nonneg_right hbCh hKpos.le
      have hb' : γ * b * K ≤ γ * b * K * (b : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ (b : ℝ) ^ 3 := one_le_pow₀ (by linarith)
        have h0 : 0 ≤ γ * b * K := by positivity
        exact le_mul_of_one_le_right h0 this
      linarith
    exact le_of_mul_le_mul_right h1 hb3pos
  have hbE : (b : ℝ) * E ≤ γ * K * b / 64 := by
    have := mul_le_mul_of_nonneg_left hγK hbpos.le
    linarith
  have hd1 : (d1 2 b : ℝ) ≤ (a : ℝ) - 4 * h := by
    have : (d1 2 b : ℝ) ≤ b * E := c3
    linarith
  have hh0 : (0 : ℝ) ≤ h := by positivity
  -- `a < H`
  have haH : a < capH b := by
    have h8 : 8 * (a : ℝ) * b ≤ (2 : ℝ) ^ b := by
      have h1 : 8 * (a : ℝ) * b ≤ K * (b : ℝ) ^ 2 := by nlinarith
      have h2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 20 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have h3 : K * (b : ℝ) ^ 2 ≤ K * (2 : ℝ) ^ r :=
        mul_le_mul_of_nonneg_left (h2.trans h2r) hKpos.le
      linarith
    have hsq : Real.sqrt b ≤ b := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hsq0 : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbpos
    have hfl : (2 : ℝ) ^ b / Real.sqrt b - 1 < capH b := by
      unfold capH
      exact Nat.sub_one_lt_floor _
    have hdiv : (2 : ℝ) ^ b / b ≤ (2 : ℝ) ^ b / Real.sqrt b :=
      div_le_div_of_nonneg_left (by positivity) hsq0 hsq
    have h8' : 8 * (a : ℝ) ≤ (2 : ℝ) ^ b / b := by
      rw [le_div_iff₀ hbpos]
      exact h8
    have ha1 : (1 : ℝ) ≤ a := by
      have : (0 : ℝ) < a := by
        have : 0 < γ * K * b / 32 := by positivity
        linarith
      have h' : 0 < a := by exact_mod_cast this
      exact_mod_cast h'
    have : (a : ℝ) < capH b := by linarith
    exact_mod_cast this
  have hm : mOf b a = a := by
    unfold mOf
    exact min_eq_left haH.le
  have hd : dStar 2 b a h = d1 2 b := by
    unfold dStar
    rw [hm]
    apply min_eq_right
    push_cast
    linarith
  refine ⟨haH, by linarith, by rw [hm]; linarith, by rw [hd]; exact c1, ?_⟩
  refine (tau_le 2 b a h ck hck hd c2).trans ?_
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  -- `d₁ ≥ √M b^0.475 / 200`
  have hD := D1_two_ge b
  have hdl := lt_d1 2 b
  have hfin : Real.sqrt (2 ^ b) * (b : ℝ) ^ (0.475 : ℝ) / 200 ≤ d1 2 b := by linarith
  have : ck / 400 * (Real.sqrt (2 ^ b) * (b : ℝ) ^ (0.475 : ℝ)) ≤ ck / 2 * d1 2 b := by
    have := mul_le_mul_of_nonneg_left hfin (show (0 : ℝ) ≤ ck / 2 by positivity)
    linarith
  linarith

end

end SelectiveLookup
