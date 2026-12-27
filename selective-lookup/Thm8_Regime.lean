module

public import Thm8_Upper
public import Thm8_Lower

/-!
# Theorem 8: the regime `c₀ M/b ≤ B ≤ C₀ M/b`

The two sides of Theorem 8 are combined here. For `b` past an explicit threshold the
hypotheses of the covering construction hold; for smaller `b` both `b` and `B` are bounded
by constants depending only on `c₀` and `C₀`, and the estimate is trivial.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- The threshold on the word length. -/
def bthr (c₀ C₀ : ℝ) : ℕ := 25000 + ⌈100 / c₀⌉₊ + ⌈C₀⌉₊

theorem cube_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 27 ≤ Real.exp x := by
  have h1 : 1 + x / 3 ≤ Real.exp (x / 3) := by
    have := Real.add_one_le_exp (x / 3)
    linarith
  have h2 : Real.exp x = (Real.exp (x / 3)) ^ (3 : ℕ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : (x / 3) ^ (3 : ℕ) ≤ (Real.exp (x / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by linarith) (by linarith) 3
  rw [h2]
  calc x ^ 3 / 27 = (x / 3) ^ (3 : ℕ) := by ring
    _ ≤ (Real.exp (x / 3)) ^ (3 : ℕ) := h3

theorem pow_two_ge (b : ℕ) : ((b : ℝ)) ^ 3 / 82 ≤ (2 : ℝ) ^ b := by
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hpow : (2 : ℝ) ^ b = Real.exp ((b : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hc := cube_le_exp (x := (b : ℝ) * Real.log 2) (by positivity)
  rw [hpow]
  refine le_trans ?_ hc
  have hcube : ((b : ℝ) * 0.6931471803) ^ 3 ≤ ((b : ℝ) * Real.log 2) ^ 3 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    nlinarith [hl2, hb0]
  nlinarith [hcube, hb0, pow_nonneg hb0 3]

theorem b_le_B {c₀ : ℝ} (hc₀ : 0 < c₀) {b B : ℕ} (hb1 : 1 ≤ b) (hbt : ⌈100 / c₀⌉₊ ≤ b)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) : b ≤ B := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hge : (100 : ℝ) / c₀ ≤ (b : ℝ) := by
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast hbt
  have h100 : (100 : ℝ) ≤ c₀ * b := by
    rw [div_le_iff₀ hc₀] at hge
    linarith
  have hp := pow_two_ge b
  have hkey : (b : ℝ) ≤ c₀ * 2 ^ b / b := by
    rw [le_div_iff₀ hbR]
    nlinarith [hp, hbR, h100, hc₀.le, sq_nonneg ((b : ℝ))]
  have : (b : ℝ) ≤ (B : ℝ) := le_trans hkey hlow
  exact_mod_cast this

theorem lval_sq_le {b : ℕ} (hb : 25000 ≤ b) : 32 * (lval b) ^ 2 ≤ (b : ℝ) := by
  have hbR : (25000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb2 : (2 : ℕ) ≤ b := by omega
  set w : ℝ := Real.sqrt (Real.sqrt (b : ℝ)) with hwdef
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = Real.sqrt (b : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hw4 : w ^ 4 = (b : ℝ) := by
    have h : w ^ 4 = (w ^ 2) ^ 2 := by ring
    rw [h, hw2, Real.sq_sqrt (by linarith)]
  have hwpos : 0 < w := by
    rcases hw0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hw4
      norm_num at hw4
      linarith
  have hlogw : Real.log w ≤ w / Real.exp 1 := log_le_div_e hwpos
  have hlogb : Real.log (b : ℝ) = 4 * Real.log w := by
    rw [← hw4, Real.log_pow]
    push_cast
    ring
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hL0 : 0 ≤ lval b := le_trans (by norm_num) (one_le_lval hb2)
  have hLlog : lval b * Real.log 2 = Real.log (b : ℝ) := by
    rw [lval, Real.logb]
    field_simp
  have hLe : lval b * (Real.log 2 * Real.exp 1) ≤ 4 * w := by
    have h1 : Real.log (b : ℝ) * Real.exp 1 ≤ 4 * w := by
      rw [hlogb]
      have := mul_le_mul_of_nonneg_right hlogw hepos.le
      rw [div_mul_cancel₀ _ (ne_of_gt hepos)] at this
      nlinarith [this, hepos]
    calc lval b * (Real.log 2 * Real.exp 1) = (lval b * Real.log 2) * Real.exp 1 := by ring
      _ = Real.log (b : ℝ) * Real.exp 1 := by rw [hLlog]
      _ ≤ 4 * w := h1
  have hc : (1.8838 : ℝ) ≤ Real.log 2 * Real.exp 1 := by nlinarith [hl2, he]
  have hL1 : lval b * 1.8838 ≤ 4 * w := by nlinarith [hLe, hc, hL0]
  have hL2 : 32 * (lval b) ^ 2 ≤ 145 * w ^ 2 := by nlinarith [hL1, hL0, hw0]
  have hw2big : (158 : ℝ) ≤ w ^ 2 := by nlinarith [hw4, hbR, hw0, sq_nonneg (w ^ 2 - 158)]
  nlinarith [hL2, hw2big, hw0, hw4]

theorem regime_hell {b : ℕ} (hb : 25000 ≤ b) : 4 * (ellOf b : ℝ) * lval b ≤ (b : ℝ) := by
  have hb2 : (2 : ℕ) ≤ b := by omega
  have hL0 : 0 ≤ lval b := le_trans (by norm_num) (one_le_lval hb2)
  have hell := ellOf_le_logb hb2
  have hsq := lval_sq_le hb
  nlinarith [hell, hL0, hsq]

theorem regime_hpw {b : ℕ} (hb : 25000 ≤ b) : 4 * lval b ≤ (2 : ℝ) ^ b := by
  have hb2 : (2 : ℕ) ≤ b := by omega
  have hL1 : 1 ≤ lval b := one_le_lval hb2
  have hsq := lval_sq_le hb
  have hbp : (b : ℝ) ≤ (2 : ℝ) ^ b := by
    have h := Nat.lt_two_pow_self (n := b)
    have : ((b : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast h.le
    simpa using this
  nlinarith [hsq, hL1, hbp]

theorem regime_hln {b B : ℕ} (hbB : b ≤ B) (hB : 1 ≤ B) :
    ((B : ℝ) * b + 2) ≤ Real.exp (2 * B) := by
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hbR : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbB
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have h1 : (1 : ℝ) + B ≤ Real.exp (B : ℝ) := by
    have := Real.add_one_le_exp (B : ℝ)
    linarith
  have h2 : Real.exp (2 * (B : ℝ)) = (Real.exp (B : ℝ)) ^ (2 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : ((1 : ℝ) + B) ^ (2 : ℕ) ≤ (Real.exp (B : ℝ)) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by linarith) h1 2
  rw [h2]
  nlinarith [h3, hBR, hbR, hb0]

/-! ### The upper side -/

theorem Cstar_le_one {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) : Cstar b B t r ≤ 1 :=
  Cstar_le hr (by rintro c ⟨n, enc, dec, -, -, rfl⟩; exact corr_le_one enc dec)

theorem logb_Cstar_nonpos {b B t : ℕ} {r : ℝ} (hr : 0 ≤ r) (ht : t ≤ B * b) :
    Real.logb 2 (Cstar b B t r) ≤ 0 := by
  have h2 := Cstar_pos (b := b) (B := B) (t := t) hr ht
  calc Real.logb 2 (Cstar b B t r) ≤ Real.logb 2 1 :=
        Real.logb_le_logb_of_le (by norm_num) h2 (Cstar_le_one hr)
    _ = 0 := Real.logb_one

theorem log_eq_lval {b : ℕ} (_hb : 1 ≤ b) : Real.log (b : ℝ) = lval b * Real.log 2 := by
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [lval, Real.logb]
  field_simp

theorem aval_le {b B t : ℕ} : aval b B t ≤ (B : ℝ) := by
  rw [aval]
  have : (0 : ℝ) ≤ (t : ℝ) / b := by positivity
  linarith

theorem aval_nonneg {b B t : ℕ} (hb : 1 ≤ b) (ht : t ≤ B * b) : 0 ≤ aval b B t := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have htR : (t : ℝ) ≤ (B : ℝ) * b := by exact_mod_cast ht
  rw [aval, sub_nonneg, div_le_iff₀ hbR]
  exact htR

theorem upper_large {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {b B t : ℕ} {r : ℝ}
    (hb1 : 1 ≤ b) (hbt : bthr c₀ C₀ ≤ b)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (hhigh : (B : ℝ) ≤ C₀ * 2 ^ b / b)
    (ht : t ≤ B * b) (hr : 0 ≤ r) :
    Real.logb 2 (Cstar b B t r) + max 0 (aval b B t * lval b - r) / 2
      ≤ (2 * (14 + Real.log (1 + 3 * C₀))) * B := by
  have hb25 : 25000 ≤ b := by rw [bthr] at hbt; omega
  have hbc : ⌈100 / c₀⌉₊ ≤ b := by rw [bthr] at hbt; omega
  have hbB : b ≤ B := b_le_B hc₀ hb1 hbc hlow
  have hB1 : 1 ≤ B := le_trans hb1 hbB
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hreg : (B : ℝ) * b ≤ C₀ * 2 ^ b := by
    rw [le_div_iff₀ hbR] at hhigh
    linarith
  have hup := Cstar_le_upper (b := b) (B := B) (t := t) (r := r) (C₀ := C₀) hr hC₀
    (by omega) hB1 ht hbB (regime_hell hb25) (regime_hpw hb25) (regime_hln hbB hB1) hreg
  have hpos := Cstar_pos (b := b) (B := B) (t := t) hr ht
  set CC : ℝ := 14 + Real.log (1 + 3 * C₀) with hCCdef
  have hCC : 0 < CC := by
    have : 0 < Real.log (1 + 3 * C₀) := Real.log_pos (by linarith)
    rw [hCCdef]; linarith
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hE : Real.logb 2 (Real.exp ((r * Real.log 2 - aval b B t * Real.log b) / 2 + CC * B))
      = ((r * Real.log 2 - aval b B t * Real.log b) / 2 + CC * B) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  have hlogb : Real.logb 2 (Cstar b B t r)
      ≤ ((r * Real.log 2 - aval b B t * Real.log b) / 2 + CC * B) / Real.log 2 := by
    rw [← hE]
    exact Real.logb_le_logb_of_le (by norm_num) hpos hup
  rw [log_eq_lval hb1] at hlogb
  have hsimp : ((r * Real.log 2 - aval b B t * (lval b * Real.log 2)) / 2 + CC * B)
      / Real.log 2 = (r - aval b B t * lval b) / 2 + CC * B / Real.log 2 := by
    field_simp
  rw [hsimp] at hlogb
  have hCCB : CC * B / Real.log 2 ≤ 2 * CC * B := by
    rw [div_le_iff₀ hl2pos]
    nlinarith [hCC, hBnn, hl2, mul_nonneg hCC.le hBnn]
  rcases le_or_gt (aval b B t * lval b - r) 0 with hc | hc
  · rw [max_eq_left hc]
    have := logb_Cstar_nonpos (b := b) (B := B) (t := t) hr ht
    nlinarith [hCC, hBnn]
  · rw [max_eq_right hc.le]
    linarith [hlogb, hCCB]

theorem upper_small {c₀ C₀ : ℝ} {b B t : ℕ} {r : ℝ}
    (hb1 : 1 ≤ b) (hbt : b < bthr c₀ C₀) (ht : t ≤ B * b) (hr : 0 ≤ r) :
    Real.logb 2 (Cstar b B t r) + max 0 (aval b B t * lval b - r) / 2
      ≤ Real.logb 2 (bthr c₀ C₀) * B := by
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  have hthR : (b : ℝ) ≤ (bthr c₀ C₀ : ℝ) := by
    have : b ≤ bthr c₀ C₀ := le_of_lt hbt
    exact_mod_cast this
  have hlv : lval b ≤ Real.logb 2 (bthr c₀ C₀) := by
    rw [lval]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hthR
  have hlv0 : 0 ≤ lval b := Real.logb_nonneg (by norm_num) hbR
  have hav : aval b B t ≤ (B : ℝ) := aval_le
  have hav0 : 0 ≤ aval b B t := aval_nonneg hb1 ht
  have hnp := logb_Cstar_nonpos (b := b) (B := B) (t := t) hr ht
  have hmax : max 0 (aval b B t * lval b - r) ≤ (B : ℝ) * Real.logb 2 (bthr c₀ C₀) := by
    refine max_le ?_ ?_
    · have : 0 ≤ Real.logb 2 (bthr c₀ C₀) := le_trans hlv0 hlv
      positivity
    · nlinarith [hav, hav0, hlv, hlv0, hr, hBnn]
  have hlogbnn : 0 ≤ Real.logb 2 (bthr c₀ C₀) := le_trans hlv0 hlv
  nlinarith [hnp, hmax, hBnn, hlogbnn]

/-! ### The lower side -/

theorem n0_le_aval {b B t : ℕ} (hb1 : 1 ≤ b) (ht : t ≤ B * b) :
    ((n0 b B t : ℕ) : ℝ) ≤ aval b B t + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hkb : t / b ≤ B := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact ht)
  have hcast : (((B - t / b : ℕ)) : ℝ) = (B : ℝ) - ((t / b : ℕ) : ℝ) := Nat.cast_sub hkb
  have hlt : t < (t / b + 1) * b := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have hltR : (t : ℝ) ≤ (((t / b : ℕ) : ℝ) + 1) * b := by exact_mod_cast hlt.le
  have hdiv : (t : ℝ) / b ≤ ((t / b : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hbR]
    exact hltR
  rw [n0, aval, hcast]
  linarith

theorem logb_two_three_le : Real.logb 2 3 ≤ 2 := by
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h34 : Real.log 3 ≤ 2 * Real.log 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    rw [← h4]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.logb, div_le_iff₀ hl2pos]
  linarith

set_option maxHeartbeats 1000000 in
theorem lower_large {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) {b B t : ℕ} {r : ℝ}
    (hb1 : 1 ≤ b) (hbt : bthr c₀ C₀ ≤ b)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (hhigh : (B : ℝ) ≤ C₀ * 2 ^ b / b)
    (ht : t ≤ B * b) (hr : 0 ≤ r) :
    -((5 + 1 / c₀) * B) ≤ Real.logb 2 (Cstar b B t r)
      + max 0 (aval b B t * lval b - r) / 2 := by
  have hb25 : 25000 ≤ b := by rw [bthr] at hbt; omega
  have hbc : ⌈100 / c₀⌉₊ ≤ b := by rw [bthr] at hbt; omega
  have hbC : ⌈C₀⌉₊ ≤ b := by rw [bthr] at hbt; omega
  have hbB : b ≤ B := b_le_B hc₀ hb1 hbc hlow
  have hB1 : 1 ≤ B := le_trans hb1 hbB
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
  have hbBR : (b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hbB
  have hl2 : (0.6931471803 : ℝ) ≤ Real.log 2 := le_of_lt Real.log_two_gt_d9
  have hl2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hdnn : (0 : ℝ) ≤ (B : ℝ) / c₀ := by positivity
  have hC₀b : C₀ ≤ (b : ℝ) := le_trans (Nat.le_ceil C₀) (by exact_mod_cast hbC)
  have h2bpos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hBle2b : (B : ℝ) ≤ (2 : ℝ) ^ b := by
    refine le_trans hhigh ?_
    rw [div_le_iff₀ hbR]
    nlinarith [hC₀b, h2bpos, hbR]
  have hn0BR : ((n0 b B t : ℕ) : ℝ) ≤ (B : ℝ) := by
    have : n0 b B t ≤ B := Nat.sub_le _ _
    exact_mod_cast this
  have hn0nn : (0 : ℝ) ≤ ((n0 b B t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn02b : n0 b B t ≤ 2 ^ b := by
    have h2 : ((n0 b B t : ℕ) : ℝ) ≤ (((2 ^ b : ℕ)) : ℝ) := by
      push_cast
      linarith [hn0BR, hBle2b]
    exact_mod_cast h2
  have hlogb0 : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg (by exact_mod_cast hb1)
  have hlv0 : 0 ≤ lval b := Real.logb_nonneg (by norm_num) (by exact_mod_cast hb1)
  have hlvb : lval b ≤ (b : ℝ) := by
    have h1 := lval_sq_le hb25
    have h2 : (1 : ℝ) ≤ lval b := one_le_lval (by omega)
    nlinarith [h1, h2]
  set E₀ : ℝ := ((n0 b B t : ℕ) : ℝ) * Real.log b
      + (2 : ℝ) ^ b / ((b : ℝ) * Real.exp 1) + ((n0 b B t : ℕ) : ℝ) with hE₀def
  have hE₀nn : 0 ≤ E₀ := by
    rw [hE₀def]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ b / ((b : ℝ) * Real.exp 1) := by positivity
    linarith [mul_nonneg hn0nn hlogb0, hn0nn]
  have hcapN : (capN b B t : ℝ) ≤ Real.exp E₀ := by
    rcases Nat.eq_zero_or_pos (n0 b B t) with h0 | h1
    · have hc1 : capN b B t = 1 := by
        rw [capN, Small_card, h0]
        simp
      rw [hc1, Nat.cast_one]
      exact Real.one_le_exp hE₀nn
    · exact capN_le_exp hb1 h1 hn02b
  set F : ℝ := E₀ - r * Real.log 2 with hFdef
  have hF : (binCap b B t r : ℝ) ≤ 2 * Real.exp F + 1 := by
    refine le_trans (binCap_le hr) ?_
    have h2r : (2 : ℝ) ^ r = Real.exp (r * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      ring_nf
    have hp : (0 : ℝ) < Real.exp (r * Real.log 2) := Real.exp_pos _
    have hstep : 2 * (capN b B t : ℝ) / (2 : ℝ) ^ r ≤ 2 * Real.exp F := by
      rw [h2r, hFdef, Real.exp_sub, div_le_iff₀ hp]
      have hcancel : 2 * (Real.exp E₀ / Real.exp (r * Real.log 2)) * Real.exp (r * Real.log 2)
          = 2 * Real.exp E₀ := by
        field_simp
      rw [hcancel]
      linarith [hcapN]
    linarith
  have hM : (binCap b B t r : ℝ) ≤ 3 * Real.exp (max F 0) := by
    have h1 : Real.exp F ≤ Real.exp (max F 0) := Real.exp_le_exp.mpr (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ Real.exp (max F 0) := Real.one_le_exp (le_max_right _ _)
    linarith
  have hbcpos : (0 : ℝ) < (binCap b B t r : ℝ) := by exact_mod_cast binCap_pos b B t r
  have hlb : Real.logb 2 (binCap b B t r) ≤ Real.logb 2 3 + max F 0 / Real.log 2 := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hbcpos hM
    have heq : Real.logb 2 (3 * Real.exp (max F 0))
        = Real.logb 2 3 + max F 0 / Real.log 2 := by
      rw [Real.logb_mul (by norm_num) (ne_of_gt (Real.exp_pos _))]
      congr 1
      rw [Real.logb, Real.log_exp]
    rw [heq] at h
    exact h
  set Z : ℝ := (B : ℝ) * Real.log 2 + (B : ℝ) / c₀ / 2 + (B : ℝ) with hZdef
  have hZ0 : 0 ≤ Z := by rw [hZdef]; positivity
  have h2be : (2 : ℝ) ^ b / ((b : ℝ) * Real.exp 1) ≤ (B : ℝ) / c₀ / 2 := by
    have hq : (2 : ℝ) ^ b / (b : ℝ) ≤ (B : ℝ) / c₀ := by
      rw [div_le_div_iff₀ hbR hc₀, div_le_iff₀ hbR] at *
      linarith
    have heq : (2 : ℝ) ^ b / ((b : ℝ) * Real.exp 1) = ((2 : ℝ) ^ b / (b : ℝ)) / Real.exp 1 := by
      field_simp
    rw [heq, div_le_iff₀ (Real.exp_pos 1)]
    nlinarith [hq, he2, hdnn, mul_nonneg hdnn (by linarith : (0 : ℝ) ≤ Real.exp 1 - 2)]
  have hn0a := n0_le_aval (b := b) (B := B) (t := t) hb1 ht
  have hE₀le : E₀ ≤ aval b B t * lval b * Real.log 2 + Z := by
    rw [hE₀def, hZdef, log_eq_lval hb1]
    have h1 : ((n0 b B t : ℕ) : ℝ) * lval b ≤ aval b B t * lval b + lval b := by
      nlinarith [hn0a, hlv0]
    have h2 : lval b ≤ (B : ℝ) := le_trans hlvb hbBR
    have h3 : ((n0 b B t : ℕ) : ℝ) * lval b * Real.log 2
        ≤ (aval b B t * lval b + lval b) * Real.log 2 :=
      mul_le_mul_of_nonneg_right h1 hl2pos.le
    have h4 : lval b * Real.log 2 ≤ (B : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right h2 hl2pos.le
    linarith [h3, h4, h2be, hn0BR]
  have hmaxF : max F 0 ≤ Real.log 2 * max 0 (aval b B t * lval b - r) + Z := by
    refine max_le ?_ ?_
    · have h1 : aval b B t * lval b - r ≤ max 0 (aval b B t * lval b - r) := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_left h1 hl2pos.le
      rw [hFdef]
      linarith [hE₀le, h2]
    · have h1 : (0 : ℝ) ≤ max 0 (aval b B t * lval b - r) := le_max_left _ _
      linarith [mul_nonneg hl2pos.le h1, hZ0]
  have hlow2 := logb_Cstar_lower (b := b) (B := B) (t := t) (r := r) hr ht
  have hl3 := logb_two_three_le
  have hl30 : (0 : ℝ) ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hmaxnn : (0 : ℝ) ≤ max 0 (aval b B t * lval b - r) := le_max_left _ _
  have hdivF : max F 0 / Real.log 2 ≤ max 0 (aval b B t * lval b - r) + Z / Real.log 2 := by
    rw [div_le_iff₀ hl2pos]
    have hc2 : (max 0 (aval b B t * lval b - r) + Z / Real.log 2) * Real.log 2
        = Real.log 2 * max 0 (aval b B t * lval b - r) + Z := by
      field_simp
    rw [hc2]
    exact hmaxF
  have hZdiv : Z / Real.log 2 ≤ 1.45 * Z := by
    rw [div_le_iff₀ hl2pos]
    nlinarith [hZ0, hl2]
  have hZle : Z ≤ 2 * (B : ℝ) + (B : ℝ) / c₀ := by
    rw [hZdef]
    have hl2u : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
    nlinarith [hBnn, hdnn, hl2u]
  have hA : ((n0 b B t : ℕ) : ℝ) * Real.logb 2 3 ≤ 2 * (B : ℝ) := by
    nlinarith [hn0BR, hl3, hl30, hn0nn]
  have hB2 : Real.logb 2 (binCap b B t r)
      ≤ 2 + max 0 (aval b B t * lval b - r) + 1.45 * Z := by
    linarith [hlb, hdivF, hZdiv, hl3]
  have hstep : -(3.45 * (B : ℝ)) - 1 - 0.725 * ((B : ℝ) / c₀)
      ≤ Real.logb 2 (Cstar b B t r) + max 0 (aval b B t * lval b - r) / 2 := by
    linarith [hlow2, hA, hB2, hZle]
  have heq : (5 + 1 / c₀) * (B : ℝ) = 5 * (B : ℝ) + (B : ℝ) / c₀ := by
    field_simp
  rw [heq]
  linarith [hstep, hB1R, hdnn]

theorem lower_small {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) {b B t : ℕ} {r : ℝ}
    (hb1 : 1 ≤ b) (hbt : b < bthr c₀ C₀)
    (hlow : c₀ * 2 ^ b / b ≤ (B : ℝ)) (ht : t ≤ B * b) (hr : 0 ≤ r) :
    -((2 + (bthr c₀ C₀ : ℝ) / c₀) * B) ≤ Real.logb 2 (Cstar b B t r)
      + max 0 (aval b B t * lval b - r) / 2 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  have hmaxnn : (0 : ℝ) ≤ max 0 (aval b B t * lval b - r) := le_max_left _ _
  have hl3 := logb_two_three_le
  have hl30 : (0 : ℝ) ≤ Real.logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hn0nn : (0 : ℝ) ≤ ((n0 b B t : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0BR : ((n0 b B t : ℕ) : ℝ) ≤ (B : ℝ) := by
    have : n0 b B t ≤ B := Nat.sub_le _ _
    exact_mod_cast this
  have hbcle : binCap b B t r ≤ capN b B t := by
    have h1 := capN_pos b B t
    have h2 : (capN b B t - 1) / nbins r ≤ capN b B t - 1 := Nat.div_le_self _ _
    rw [binCap]
    omega
  have hcap : (binCap b B t r : ℝ) ≤ (2 : ℝ) ^ (2 ^ b) := by
    refine le_trans ?_ (capN_le_pow b B t)
    exact_mod_cast hbcle
  have hbcpos : (0 : ℝ) < (binCap b B t r : ℝ) := by exact_mod_cast binCap_pos b B t r
  have hlb : Real.logb 2 (binCap b B t r) ≤ ((2 ^ b : ℕ) : ℝ) := by
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) hbcpos hcap
    have heq : Real.logb 2 ((2 : ℝ) ^ (2 ^ b)) = ((2 ^ b : ℕ) : ℝ) := by
      rw [Real.logb, Real.log_pow]
      field_simp
    rw [heq] at h
    exact h
  have hdnn : (0 : ℝ) ≤ (B : ℝ) / c₀ := by positivity
  have h2bB : ((2 ^ b : ℕ) : ℝ) ≤ (b : ℝ) * ((B : ℝ) / c₀) := by
    have hcast : (((2 ^ b : ℕ)) : ℝ) = (2 : ℝ) ^ b := by push_cast; ring
    rw [div_le_iff₀ hbR] at hlow
    rw [hcast]
    rw [mul_div_assoc'] at *
    rw [le_div_iff₀ hc₀]
    linarith
  have hbthr : (b : ℝ) ≤ (bthr c₀ C₀ : ℝ) := by
    have : b ≤ bthr c₀ C₀ := le_of_lt hbt
    exact_mod_cast this
  have hthrnn : (0 : ℝ) ≤ (bthr c₀ C₀ : ℝ) := Nat.cast_nonneg _
  have hlow2 := logb_Cstar_lower (b := b) (B := B) (t := t) (r := r) hr ht
  have hA : ((n0 b B t : ℕ) : ℝ) * Real.logb 2 3 ≤ 2 * (B : ℝ) := by
    nlinarith [hn0BR, hl3, hl30, hn0nn]
  have hBd : Real.logb 2 (binCap b B t r) ≤ (bthr c₀ C₀ : ℝ) * ((B : ℝ) / c₀) :=
    le_trans hlb (le_trans h2bB (mul_le_mul_of_nonneg_right hbthr hdnn))
  have hstep : -(2 * (B : ℝ)) - (bthr c₀ C₀ : ℝ) * ((B : ℝ) / c₀) / 2
      ≤ Real.logb 2 (Cstar b B t r) := by
    linarith [hlow2, hA, hBd]
  have heq : (2 + (bthr c₀ C₀ : ℝ) / c₀) * (B : ℝ)
      = 2 * (B : ℝ) + (bthr c₀ C₀ : ℝ) * ((B : ℝ) / c₀) := by
    field_simp
  rw [heq]
  linarith [hstep, hmaxnn, mul_nonneg hthrnn hdnn]

/-! ### Theorem 8, main assertion -/

theorem theorem8_bounds : Theorem8Bounds := by
  intro c₀ C₀ hc₀ hC₀
  refine ⟨(2 * (14 + Real.log (1 + 3 * C₀)) + Real.logb 2 (bthr c₀ C₀))
      + ((5 + 1 / c₀) + (2 + (bthr c₀ C₀ : ℝ) / c₀)), ?_⟩
  intro b B t r hb1 hlow hhigh ht hr
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  have hBpos : (0 : ℝ) < (B : ℝ) := by
    refine lt_of_lt_of_le ?_ hlow
    positivity
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := hBpos.le
  refine ⟨Cstar_pos hr ht, ?_⟩
  have hrw : ((B : ℝ) - (t : ℝ) / b) * Real.logb 2 b = aval b B t * lval b := rfl
  rw [hrw, abs_le]
  have hCC : (0 : ℝ) ≤ 2 * (14 + Real.log (1 + 3 * C₀)) := by
    have : 0 < Real.log (1 + 3 * C₀) := Real.log_pos (by linarith)
    linarith
  have hthrnn : (0 : ℝ) ≤ Real.logb 2 (bthr c₀ C₀) :=
    Real.logb_nonneg (by norm_num) (by
      have : (1 : ℕ) ≤ bthr c₀ C₀ := by rw [bthr]; omega
      exact_mod_cast this)
  have hKL1 : (0 : ℝ) ≤ 5 + 1 / c₀ := by positivity
  have hKL2 : (0 : ℝ) ≤ 2 + (bthr c₀ C₀ : ℝ) / c₀ := by positivity
  constructor
  · -- lower
    rcases le_or_gt (bthr c₀ C₀) b with hb | hb
    · have h := lower_large hc₀ hC₀ hb1 hb hlow hhigh ht hr
      nlinarith [h, hBnn, hCC, hthrnn, hKL2]
    · have h := lower_small hc₀ hb1 hb hlow ht hr
      nlinarith [h, hBnn, hCC, hthrnn, hKL1]
  · -- upper
    rcases le_or_gt (bthr c₀ C₀) b with hb | hb
    · have h := upper_large hc₀ hC₀ hb1 hb hlow hhigh ht hr
      nlinarith [h, hBnn, hthrnn, hKL1, hKL2]
    · have h := upper_small (c₀ := c₀) (C₀ := C₀) hb1 hb ht hr
      nlinarith [h, hBnn, hCC, hKL1, hKL2]

end

end ReadPrice

end SelectiveLookup
