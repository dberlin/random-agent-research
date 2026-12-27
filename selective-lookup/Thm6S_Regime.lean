module

public import Thm6S_Main
public import Thm6_Numerics

/-!
# Theorem 6, products: the numerical regime

For `k = k' + 2`, `CR > 0`, the constants `ckOf`, `BkOf` are fixed, and
`regime_ev` shows that `Regime k' CR (ckOf k') (BkOf k' CR) b` holds for all
large `b`. All powers of `b` are written through `u = b^(1/80)`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace Thm6S

open Thm6

noncomputable section

/-- `b^(1/80)`. -/
def uu (b : ℕ) : ℝ := (b : ℝ) ^ (1 / 80 : ℝ)

theorem uu_pos {b : ℕ} (hb : 1 ≤ b) : 0 < uu b :=
  Real.rpow_pos_of_pos (by exact_mod_cast hb) _

theorem one_le_uu {b : ℕ} (hb : 1 ≤ b) : 1 ≤ uu b :=
  Real.one_le_rpow (by exact_mod_cast hb) (by norm_num)

theorem rpow_uu (b r : ℕ) : (b : ℝ) ^ ((r : ℝ) / 80) = uu b ^ r := by
  rw [uu, ← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
  congr 1
  ring

theorem b_uu (b : ℕ) : (b : ℝ) = uu b ^ 80 := by
  rw [← rpow_uu]; norm_num

theorem bet_uu {b : ℕ} : bet b = 1 / uu b ^ 10 := by
  rw [bet, ← rpow_uu, Real.rpow_neg (Nat.cast_nonneg b), one_div]
  norm_num

theorem p05_uu (b : ℕ) : (b : ℝ) ^ (0.05 : ℝ) = uu b ^ 4 := by
  rw [← rpow_uu]; norm_num

theorem p95_uu (b : ℕ) : (b : ℝ) ^ (0.95 : ℝ) = uu b ^ 76 := by
  rw [← rpow_uu]; norm_num

theorem sqrt_uu (b : ℕ) : Real.sqrt b = uu b ^ 40 := by
  rw [Real.sqrt_eq_rpow, ← rpow_uu]; norm_num

/-- Eventually `K ≤ u^r`. -/
theorem ev_uu (K : ℝ) (r : ℕ) (hr : 0 < r) : ∃ N : ℕ, ∀ b ≥ N, K ≤ uu b ^ r := by
  obtain ⟨N, hN⟩ := ev_rpow_ge K ((r : ℝ) / 80) (by positivity)
  exact ⟨N, fun b hb => (hN b hb).trans (le_of_eq (rpow_uu b r))⟩

theorem W0_uu (b : ℕ) : W0 b = (2 : ℝ) ^ b / (32 * uu b ^ 4) := by
  rw [W0, p05_uu]

theorem eta_uu (k' b : ℕ) : eta k' b = 2 * (k' + 2 : ℕ) / uu b ^ 10 := by
  rw [eta, bet_uu]; ring

/-! ### The easy fields -/

theorem f_hβ {b : ℕ} (h : 3 ≤ uu b ^ 10) : 2 * bet b < 1 := by
  rw [bet_uu, mul_one_div, div_lt_one (by positivity)]
  linarith

theorem f_gam0 (b : ℕ) : 0 < gam b := Real.rpow_pos_of_pos two_pos _

theorem f_gam1 {b : ℕ} (hb : 1 ≤ b) : gam b < 1 := by
  refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
  have : (1 : ℝ) ≤ b := by exact_mod_cast hb
  linarith

theorem f_fine (b : ℕ) : ((2 : ℝ) ^ b) ^ (-(1 / 5 : ℝ)) ≤ gam b := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, gam]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  linarith

theorem f_w32 {b : ℕ} (hb : 1 ≤ b) : W0 b ≤ (2 : ℝ) ^ b / 32 := by
  rw [W0_uu]
  have h1 : 1 ≤ uu b ^ 4 := one_le_pow₀ (one_le_uu hb)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) < 2 ^ b := by positivity
  nlinarith

theorem f_w8 {b : ℕ} (hb : 1 ≤ b) : W0 b ≤ 8 * ((2 : ℝ) ^ b / (b : ℝ) ^ (0.05 : ℝ)) := by
  rw [W0_uu, p05_uu]
  have h1 : 0 < uu b ^ 4 := pow_pos (uu_pos hb) 4
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) h1]
  have : (0 : ℝ) < 2 ^ b := by positivity
  nlinarith

theorem f_heta {k' b : ℕ} (hb : 1 ≤ b) (h : 8 * (k' + 2 : ℕ) ≤ uu b ^ 5) :
    0 < 4 * eta k' b ∧ 4 * eta k' b ≤ 1 / uu b ^ 5 := by
  have hu := uu_pos hb
  have hu1 := one_le_uu hb
  rw [eta_uu]
  refine ⟨by positivity, ?_⟩
  rw [show uu b ^ 10 = uu b ^ 5 * uu b ^ 5 by ring, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : 0 < uu b ^ 5 := by positivity
  nlinarith

theorem f_rem {b : ℕ} (hb : 1 ≤ b) (h : 2 * (b : ℝ) + 2 ≤ ((2 : ℝ) ^ b) ^ (0.55 : ℝ)) :
    ∀ p : ℕ, ((2 : ℝ) ^ b) ^ (0.55 : ℝ) < 2 * p →
      0 < p - Nat.log 2 b ∧ (2 : ℝ) ^ (p - Nat.log 2 b - 1) / 2 ^ p + bet b ≤ 2 * bet b := by
  intro p hp
  set L := Nat.log 2 b with hL
  have hLb : L < b := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_log_le_self 2 (by omega))
  have hpb : (b : ℝ) + 1 < p := by linarith
  have hpb' : b + 1 < p := by exact_mod_cast hpb
  refine ⟨by omega, ?_⟩
  have hbL : b < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two b
  have e : (2 : ℝ) ^ (p - L - 1) / 2 ^ p = 1 / 2 ^ (L + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1
    omega
  rw [e]
  have h1 : (1 : ℝ) / 2 ^ (L + 1) ≤ 1 / b := by
    have : (b : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hbL
    exact one_div_le_one_div_of_le (by exact_mod_cast hb) this.le
  have h2 : (1 : ℝ) / b ≤ bet b := by
    rw [bet_uu, b_uu]
    have hu1 := one_le_uu hb
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu1 (by norm_num))
  linarith

/-! ### Facts about `D₁` -/

theorem D1_pow (k b : ℕ) (hk : k ≠ 0) :
    D1 k b ^ k = (1 / 10000 : ℝ) * 2 ^ b * (b : ℝ) ^ (0.95 : ℝ) := by
  rw [D1, one_div (k : ℝ)]
  exact Real.rpow_inv_natCast_pow (by positivity) hk

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

theorem two_pow_le_exp (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ zero_le_two two_le_exp_one n

/-- `D₁^(k-1) ≤ b M / 2^(b/k)` once `2^(b/k) ≤ D₁`. -/
theorem D1_pow_pred (k' b : ℕ) (hb : 1 ≤ b) (hD : (2 : ℝ) ^ ((b : ℝ) / (k' + 2 : ℕ)) ≤ D1 (k' + 2) b) :
    D1 (k' + 2) b ^ (k' + 1) ≤
      b * 2 ^ b / (2 : ℝ) ^ ((b : ℝ) / (k' + 2 : ℕ)) := by
  set T := (2 : ℝ) ^ ((b : ℝ) / (k' + 2 : ℕ)) with hT
  have hT0 : 0 < T := Real.rpow_pos_of_pos two_pos _
  have hD0 : 0 < D1 (k' + 2) b := lt_of_lt_of_le hT0 hD
  have hp := D1_pow (k' + 2) b (by omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h95 : (b : ℝ) ^ (0.95 : ℝ) ≤ b := by
    calc (b : ℝ) ^ (0.95 : ℝ) ≤ (b : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hb1 (by norm_num)
      _ = b := Real.rpow_one _
  rw [le_div_iff₀ hT0]
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have key : D1 (k' + 2) b ^ (k' + 1) * D1 (k' + 2) b ≤ b * 2 ^ b := by
    rw [← pow_succ, hp]
    nlinarith [Real.rpow_nonneg (Nat.cast_nonneg b) (0.95 : ℝ)]
  calc D1 (k' + 2) b ^ (k' + 1) * T ≤ D1 (k' + 2) b ^ (k' + 1) * D1 (k' + 2) b :=
        mul_le_mul_of_nonneg_left hD (by positivity)
    _ ≤ _ := key

/-! ### `hg`, `hR`, `hoef` -/

theorem f_hg (k' b : ℕ) (hb : 2 ≤ b)
    (hD : (2 : ℝ) ^ ((b : ℝ) / (k' + 2 : ℕ)) ≤ D1 (k' + 2) b)
    (hT : (64 * ((KK k' : ℝ) * 2 ^ (k' + 1)) + 64) * (b : ℝ) ^ 3 ≤
      (2 : ℝ) ^ ((b : ℝ) / (k' + 2 : ℕ))) :
    ∀ d ≤ d1 (k' + 2) b, (2 * ((KK k' * (d + 1) ^ (k' + 1) : ℕ) + 1) : ℝ) ≤ W0 b := by
  intro d hd
  set T := (2 : ℝ) ^ ((b : ℝ) / (k' + 2 : ℕ)) with hTdef
  set M : ℝ := 2 ^ b with hM
  set A : ℝ := (KK k' : ℝ) * 2 ^ (k' + 1) with hA
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hT0 : 0 < T := Real.rpow_pos_of_pos two_pos _
  have hA0 : 0 ≤ A := by positivity
  have hTM : T ≤ M := by
    rw [hTdef, hM, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hD1 : 1 ≤ D1 (k' + 2) b := le_trans (Real.one_le_rpow one_le_two (by positivity)) hD
  have hdD : (d : ℝ) ≤ D1 (k' + 2) b := le_trans (by exact_mod_cast hd) (d1_le _ _)
  have hpow : ((d + 1 : ℕ) : ℝ) ^ (k' + 1) ≤ 2 ^ (k' + 1) * (b * M / T) := by
    calc ((d + 1 : ℕ) : ℝ) ^ (k' + 1) ≤ (2 * D1 (k' + 2) b) ^ (k' + 1) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          push_cast; linarith
      _ = 2 ^ (k' + 1) * D1 (k' + 2) b ^ (k' + 1) := by rw [mul_pow]
      _ ≤ 2 ^ (k' + 1) * (b * M / T) :=
          mul_le_mul_of_nonneg_left (D1_pow_pred k' b (by omega) hD) (by positivity)
  have hb3 : (b : ℝ) ^ 3 = b * b * b := by ring
  have hX : A * (b * M / T) ≤ M / (128 * b) := by
    rw [mul_div_assoc', div_le_div_iff₀ hT0 (by positivity)]
    have h1 : 128 * b * (A * b) ≤ T := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ M by positivity)]
  have h64 : 64 * (b : ℝ) ^ 3 ≤ T := by
    refine le_trans ?_ hT
    have : 0 ≤ A * (b : ℝ) ^ 3 := by positivity
    nlinarith
  have h1M : 1 ≤ M / (128 * b) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hW : M / (32 * b) ≤ W0 b := by
    rw [W0_uu]
    have := uu_pos (show 1 ≤ b by omega)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [b_uu]
    have := one_le_uu (show 1 ≤ b by omega)
    nlinarith [pow_le_pow_right₀ this (show 4 ≤ 80 by norm_num)]
  refine le_trans ?_ hW
  push_cast
  have e1 : (KK k' : ℝ) * ((d : ℝ) + 1) ^ (k' + 1) ≤ M / (128 * b) := by
    have := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ KK k' by positivity)
    push_cast at this
    calc (KK k' : ℝ) * ((d : ℝ) + 1) ^ (k' + 1) ≤ (KK k' : ℝ) * (2 ^ (k' + 1) * (b * M / T)) := this
      _ = A * (b * M / T) := by rw [hA]; ring
      _ ≤ _ := hX
  have e2 : M / (32 * b) = 4 * (M / (128 * b)) := by field_simp; ring
  rw [e2]
  linarith

theorem f_hR (k' b : ℕ) (hb : 300 * (k' + 3) ≤ b) :
    ∀ d ≤ d1 (k' + 2) b, ∀ w : ℕ, W0 b ≤ w →
      gam b * 2 ^ ((2 * d.choose (k' + 2) / w + 1) + (k' + 2)) ≤ 1 := by
  intro d hd w hw
  have hb1 : 1 ≤ b := by omega
  have hu := uu_pos hb1
  have hW0 : 0 < W0 b := by rw [W0_uu]; positivity
  have hw0 : (0 : ℝ) < w := lt_of_lt_of_le hW0 hw
  set q := 2 * d.choose (k' + 2) / w with hq
  have hq1 : (q : ℝ) ≤ 2 * (d.choose (k' + 2) : ℝ) / w := by
    rw [hq]
    have := Nat.cast_div_le (α := ℝ) (m := 2 * d.choose (k' + 2)) (n := w)
    push_cast at this
    exact this
  have hC : (d.choose (k' + 2) : ℝ) ≤ D1 (k' + 2) b ^ (k' + 2) := by
    have h1 : d.choose (k' + 2) ≤ d ^ (k' + 2) := Nat.choose_le_pow d (k' + 2)
    have h2 : (d : ℝ) ≤ D1 (k' + 2) b := le_trans (by exact_mod_cast hd) (d1_le _ _)
    calc (d.choose (k' + 2) : ℝ) ≤ (d : ℝ) ^ (k' + 2) := by exact_mod_cast h1
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  rw [D1_pow _ _ (by omega), p95_uu] at hC
  have hq2 : (q : ℝ) ≤ 64 / 10000 * (b : ℝ) := by
    refine hq1.trans ?_
    rw [div_le_iff₀ hw0]
    have hM : (0 : ℝ) < 2 ^ b := by positivity
    have h3 : 64 / 10000 * (b : ℝ) * W0 b = 2 / 10000 * 2 ^ b * uu b ^ 76 := by
      rw [W0_uu, b_uu]; field_simp; ring
    have h4 : 64 / 10000 * (b : ℝ) * W0 b ≤ 64 / 10000 * (b : ℝ) * w :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    nlinarith
  rw [gam, ← Real.rpow_natCast, ← Real.rpow_add two_pos]
  refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two ?_
  have hbk : (300 : ℝ) * (k' + 3) ≤ b := by exact_mod_cast hb
  push_cast
  linarith

theorem f_hoef (k' b : ℕ) (hb : 1 ≤ b)
    (hd1 : (d1 (k' + 2) b : ℝ) ≤ b * (2 : ℝ) ^ ((1 / 2 : ℝ) * b))
    (hT : 32 * (b : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((3 / 100 : ℝ) * b)) :
    ∀ p d nΛ : ℕ, ((2 : ℝ) ^ b) ^ (0.55 : ℝ) < 2 * p → d ≤ d1 (k' + 2) b →
      (nΛ : ℝ) ≤ ((2 : ℝ) ^ b) ^ 2 →
      (2 : ℝ) ^ d * nΛ * (2 * Real.exp (-(gam b ^ 2 * ((p - Nat.log 2 b : ℕ) : ℝ) / 2))) < 1 := by
  intro p d nΛ hp hd hn
  set L := Nat.log 2 b with hL
  have hLb : L < b := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_log_le_self 2 (by omega))
  set S := (2 : ℝ) ^ ((1 / 2 : ℝ) * b) with hS
  set Tt := (2 : ℝ) ^ ((3 / 100 : ℝ) * b) with hTt
  set R := (2 : ℝ) ^ ((2 / 100 : ℝ) * b) with hR
  have hS1 : 1 ≤ S := Real.one_le_rpow one_le_two (by positivity)
  have hR0 : 0 < R := Real.rpow_pos_of_pos two_pos _
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb3 : 1 ≤ (b : ℝ) ^ 3 := one_le_pow₀ hb1
  have hbb : (b : ℝ) ≤ (b : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hb1 (show 1 ≤ 3 by norm_num)
  have h55 : ((2 : ℝ) ^ b) ^ (0.55 : ℝ) = S * Tt * R := by
    rw [hS, hTt, hR, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 1; ring
  have hg2 : gam b ^ 2 * R = 1 := by
    rw [gam, hR, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    rw [show -((b : ℝ) / 100) * ((2 : ℕ) : ℝ) + 2 / 100 * b = 0 by push_cast; ring, Real.rpow_zero]
  have hTt1 : 1 ≤ Tt := Real.one_le_rpow one_le_two (by positivity)
  have hpL : ((p - L : ℕ) : ℝ) ≥ p - b := by
    have hpb : b < p := by
      have : (b : ℝ) < p := by
        have : 2 * (b : ℝ) < S * Tt * R := by
          have h1 : 1 ≤ S * Tt := one_le_mul_of_one_le_of_one_le hS1 hTt1
          have h2 : 32 * (b : ℝ) ^ 3 ≤ S * Tt * R := by
            have hR1 : 1 ≤ R := Real.one_le_rpow one_le_two (by positivity)
            nlinarith
          nlinarith
        linarith
      exact_mod_cast this
    rw [Nat.cast_sub (by omega)]
    have : (L : ℝ) ≤ b := by exact_mod_cast hLb.le
    linarith
  -- the exponent
  have hX : (d : ℝ) + 2 * b + 1 < gam b ^ 2 * ((p - L : ℕ) : ℝ) / 2 := by
    have hg0 : 0 ≤ gam b ^ 2 := by positivity
    have hg1 : gam b ^ 2 ≤ 1 := by
      have := f_gam1 hb
      have := f_gam0 b
      nlinarith
    have e1 : gam b ^ 2 * ((p - L : ℕ) : ℝ) ≥ gam b ^ 2 * p - gam b ^ 2 * b := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hpL hg0
    have e2 : 2 * (gam b ^ 2 * p) > S * Tt := by
      have : 0 < gam b ^ 2 := by have := f_gam0 b; positivity
      rw [h55] at hp
      have h := mul_lt_mul_of_pos_left hp this
      have e3 : gam b ^ 2 * (S * Tt * R) = S * Tt := by
        rw [show gam b ^ 2 * (S * Tt * R) = (gam b ^ 2 * R) * (S * Tt) by ring, hg2, one_mul]
      rw [e3] at h
      linarith
    have hdd : (d : ℝ) ≤ b * S := le_trans (by exact_mod_cast hd) hd1
    have e4 : gam b ^ 2 * b ≤ b := by nlinarith
    have e5 : 8 * (b : ℝ) ^ 3 * S ≤ S * Tt / 4 := by nlinarith
    have e6 : (b : ℝ) * S + 2 * b + 1 + b / 2 < 8 * (b : ℝ) ^ 3 * S := by
      have f1 : (b : ℝ) * S ≤ (b : ℝ) ^ 3 * S := mul_le_mul_of_nonneg_right hbb (by positivity)
      have f2 : (b : ℝ) ≤ b * S := by nlinarith
      nlinarith
    nlinarith
  have hexp : (2 : ℝ) ^ d * nΛ * 2 ≤ Real.exp ((d : ℝ) + 2 * b + 1) := by
    rw [Real.exp_add, Real.exp_add]
    have h1 := two_pow_le_exp d
    have h2 : (nΛ : ℝ) ≤ Real.exp (2 * b) := by
      refine hn.trans ?_
      rw [← pow_mul, show (2 * (b : ℝ)) = ((b * 2 : ℕ) : ℝ) by push_cast; ring]
      exact two_pow_le_exp _
    exact mul_le_mul (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Real.exp_pos _).le) two_le_exp_one
      zero_le_two (by positivity)
  calc (2 : ℝ) ^ d * nΛ * (2 * Real.exp (-(gam b ^ 2 * ((p - L : ℕ) : ℝ) / 2)))
      = ((2 : ℝ) ^ d * nΛ * 2) * Real.exp (-(gam b ^ 2 * ((p - L : ℕ) : ℝ) / 2)) := by ring
    _ ≤ Real.exp ((d : ℝ) + 2 * b + 1) * Real.exp (-(gam b ^ 2 * ((p - L : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
    _ = Real.exp ((d : ℝ) + 2 * b + 1 - gam b ^ 2 * ((p - L : ℕ) : ℝ) / 2) := by
        rw [← Real.exp_add]; ring_nf
    _ < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith

/-! ### The first term -/

theorem log_ge_one {b : ℕ} (hb : 3 ≤ b) : 1 ≤ Real.log b := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have := Real.exp_one_lt_d9
  linarith

theorem frac_le (A v w c : ℝ) (hA : 0 ≤ A) (hv : 0 < v) (hw : 0 < w) (h : 8192 * c ≤ w) :
    c * (A / (v * w)) ≤ A / (8192 * v) := by
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hA hv.le)]

theorem f_t1 (k' b : ℕ) (CR : ℝ) (hCR : 0 ≤ CR) (hb : 3 ≤ b)
    (hk : 8 * (k' + 2 : ℕ) ≤ uu b ^ 5)
    (h36 : 16384 ≤ uu b ^ 36) (h76 : 16384 * CR ≤ uu b ^ 76)
    (h16 : 524288 * ((k' + 2 : ℕ) : ℝ) ^ 2 ≤ uu b ^ 16)
    (hM : 32768 * uu b ^ 4 ≤ (2 : ℝ) ^ b) :
    (b : ℝ) ^ capH b * Real.exp (CR * 2 ^ b / b) *
      ((b : ℝ) ^ (capH b / 2) * Real.exp (CR * 2 ^ b / b)) *
      (2 * (4 * eta k' b) ^ (W0 b / 4 - 1 / 2) * Real.exp (16 * eta k' b ^ 2 * 2 ^ b)) ≤ 1 / 4 := by
  have hb1 : 1 ≤ b := by omega
  have heta := f_heta (k' := k') hb1 hk
  have hW0 : W0 b = (2 : ℝ) ^ b / (32 * uu b ^ 4) := W0_uu b
  have hη2 : 16 * eta k' b ^ 2 * 2 ^ b =
      (64 * ((k' + 2 : ℕ) : ℝ) ^ 2) * ((2 : ℝ) ^ b / (uu b ^ 4 * uu b ^ 16)) := by
    rw [eta_uu]
    have := uu_pos hb1
    field_simp
    ring
  have hlogu : Real.log (uu b) = Real.log b / 80 := by
    rw [uu, Real.log_rpow (by positivity)]; ring
  have hbu : (b : ℝ) = uu b ^ 4 * uu b ^ 76 := by rw [b_uu]; ring
  have hsq : Real.sqrt b = uu b ^ 4 * uu b ^ 36 := by rw [sqrt_uu]; ring
  have hu0 : 0 < uu b := uu_pos hb1
  have hu1 : 1 ≤ uu b := one_le_uu hb1
  generalize uu b = u at *
  set M : ℝ := 2 ^ b with hMdef
  have hM0 : 0 ≤ M := by positivity
  set Lg := Real.log b with hLg
  have hL1 : 1 ≤ Lg := log_ge_one hb
  have hbpos : (0 : ℝ) < b := by positivity
  have hbexp : (b : ℝ) = Real.exp Lg := (Real.exp_log hbpos).symm
  set H := capH b with hHdef
  have hH : (H : ℝ) ≤ M / (u ^ 4 * u ^ 36) := by
    rw [hHdef, capH, ← hsq]
    exact Nat.floor_le (by positivity)
  set W := W0 b / 4 - 1 / 2 with hW
  have hX4 : M / (8192 * u ^ 4) ≥ 4 := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
  have hW64 : W / 16 = M / (8192 * u ^ 4) * 4 - 1 / 32 := by
    rw [hW, hW0]; field_simp; ring
  have hWnn : 0 ≤ W := by linarith
  -- the pieces as exponentials
  have p1 : (b : ℝ) ^ H = Real.exp (H * Lg) := by
    rw [hbexp, ← Real.exp_nat_mul]
  have p2 : (b : ℝ) ^ (H / 2) ≤ Real.exp (H * Lg) := by
    rw [hbexp, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (by linarith))
    exact_mod_cast Nat.div_le_self H 2
  have hCM : 0 ≤ CR * M / b := by positivity
  have p3 : Real.exp (CR * M / b) ≤ Real.exp (CR * M / b * Lg) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_right hCM hL1)
  have p4 : (4 * eta k' b) ^ W ≤ Real.exp (-(Lg / 16) * W) := by
    refine (Real.rpow_le_rpow heta.1.le heta.2 hWnn).trans (le_of_eq ?_)
    rw [Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow, hlogu]
    push_cast; ring
  have hη0 : 0 ≤ 16 * eta k' b ^ 2 * M := by positivity
  have p5 : Real.exp (16 * eta k' b ^ 2 * M) ≤ Real.exp (16 * eta k' b ^ 2 * M * Lg) :=
    Real.exp_le_exp.mpr (le_mul_of_one_le_right hη0 hL1)
  have p6 : (2 : ℝ) ≤ Real.exp Lg := by rw [← hbexp]; exact_mod_cast (show 2 ≤ b by omega)
  -- the exponent
  have q1 : 2 * (H : ℝ) ≤ M / (8192 * u ^ 4) :=
    (mul_le_mul_of_nonneg_left hH zero_le_two).trans
      (frac_le M _ _ 2 hM0 (by positivity) (by positivity) (by linarith))
  have q2 : 2 * (CR * M / b) ≤ M / (8192 * u ^ 4) := by
    rw [show 2 * (CR * M / b) = (2 * CR) * (M / (u ^ 4 * u ^ 76)) by rw [hbu]; ring]
    exact frac_le M _ _ _ hM0 (by positivity) (by positivity) (by linarith)
  have q3 : 16 * eta k' b ^ 2 * M ≤ M / (8192 * u ^ 4) := by
    rw [hη2]
    exact frac_le M _ _ _ hM0 (by positivity) (by positivity) (by linarith)
  set Z := (H : ℝ) + CR * M / b + H + CR * M / b + 16 * eta k' b ^ 2 * M + 1 - W / 16 with hZ
  have hZ2 : Z ≤ -2 := by
    rw [hZ, hW64]; linarith
  have hLZ : Lg * Z ≤ -2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (show 0 ≤ -Z by linarith)]
  have hexp2 : Real.exp (-2) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have := mul_le_mul two_le_exp_one two_le_exp_one (by norm_num) (Real.exp_pos 1).le
    linarith
  have hprod : (b : ℝ) ^ H * Real.exp (CR * M / b) * ((b : ℝ) ^ (H / 2) * Real.exp (CR * M / b)) *
        (2 * (4 * eta k' b) ^ W * Real.exp (16 * eta k' b ^ 2 * M))
      ≤ Real.exp (H * Lg) * Real.exp (CR * M / b * Lg) *
          (Real.exp (H * Lg) * Real.exp (CR * M / b * Lg)) *
          (Real.exp Lg * Real.exp (-(Lg / 16) * W) * Real.exp (16 * eta k' b ^ 2 * M * Lg)) := by
    have a1 := mul_le_mul p1.le p3 (Real.exp_pos _).le (Real.exp_pos _).le
    have a2 := mul_le_mul p2 p3 (Real.exp_pos _).le (Real.exp_pos _).le
    have hr : 0 ≤ (4 * eta k' b) ^ W := Real.rpow_nonneg heta.1.le W
    have a3 := mul_le_mul p6 p4 hr (Real.exp_pos _).le
    have a4 := mul_le_mul a3 p5 (Real.exp_pos _).le (by positivity)
    exact mul_le_mul (mul_le_mul a1 a2 (by positivity) (by positivity)) a4
      (mul_nonneg (mul_nonneg zero_le_two hr) (Real.exp_pos _).le) (by positivity)
  refine hprod.trans ?_
  calc Real.exp (H * Lg) * Real.exp (CR * M / b * Lg) *
          (Real.exp (H * Lg) * Real.exp (CR * M / b * Lg)) *
          (Real.exp Lg * Real.exp (-(Lg / 16) * W) * Real.exp (16 * eta k' b ^ 2 * M * Lg))
      = Real.exp (Lg * Z) := by
        simp only [← Real.exp_add]
        congr 1
        rw [hZ]; ring
    _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr hLZ
    _ ≤ 1 / 4 := hexp2

/-! ### The second term -/

/-- `c_k = 1 / (8 k! K_k 2^k 2^(k-1))`. -/
def ckOf (k' : ℕ) : ℝ :=
  1 / (8 * ((k' + 2).factorial : ℝ) * (KK k' : ℝ) * 2 ^ (k' + 2) * 2 ^ (k' + 1))

/-- `B_k = 32 k! K_k 2^(k-1) + 8 (13 + 3 C_R) + k²`. -/
def BkOf (k' : ℕ) (CR : ℝ) : ℝ :=
  32 * ((k' + 2).factorial : ℝ) * (KK k' : ℝ) * 2 ^ (k' + 1) + 8 * (13 + 3 * CR) +
    ((k' + 2 : ℕ) : ℝ) ^ 2

theorem KK_pos (k' : ℕ) : 0 < KK k' := by
  cases k' <;> simp only [KK] <;> omega

theorem ckOf_pos (k' : ℕ) : 0 < ckOf k' := by
  have := KK_pos k'
  unfold ckOf
  have : (0 : ℝ) < (k' + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  positivity

theorem BkOf_pos (k' : ℕ) (CR : ℝ) (hCR : 0 ≤ CR) : 0 < BkOf k' CR := by
  unfold BkOf
  have : (0 : ℝ) < (k' + 2).factorial := by exact_mod_cast Nat.factorial_pos _
  positivity

theorem x0_pow (k' b : ℕ) : x0 (k' + 2) b ^ (k' + 2) = ((k' + 2).factorial : ℝ) * 2 ^ b := by
  rw [x0, one_div (((k' + 2 : ℕ) : ℝ))]
  exact Real.rpow_inv_natCast_pow (by positivity) (by omega)

set_option maxHeartbeats 1000000 in
theorem f_t2 (k' b : ℕ) (CR : ℝ) (hCR : 0 ≤ CR) (hb : 1 ≤ b)
    (h2x : 2 * x0 (k' + 2) b ≤ d1 (k' + 2) b) (hD4 : 4 ≤ D1 (k' + 2) b)
    (hxb : 4 * ((k' + 2).factorial : ℝ) * (13 + 3 * CR) * b ≤ x0 (k' + 2) b)
    (h36 : 160000 * 2 ^ (k' + 2) * ((k' + 2).factorial : ℝ) * (9 + 3 * CR) ≤ uu b ^ 36) :
    ∀ d m : ℕ, x0 (k' + 2) b + BkOf k' CR * ell (k' + 2) b ≤ d → d ≤ d1 (k' + 2) b →
      (d < d1 (k' + 2) b → m ≤ 2 * d) → m ≤ capH b →
      (2 : ℝ) ^ b + KK k' * (uOf k' (ckOf k') b d + 3) * (d + 1) ^ (k' + 1) +
        (3 * b + 1) * m + 5 + 3 * CR ≤ d.choose (k' + 2) := by
  intro d m hdx hdd1 hm2 hmH
  set kf : ℝ := ((k' + 2).factorial : ℝ) with hkf
  set KR : ℝ := (KK k' : ℝ) with hKR
  set x := x0 (k' + 2) b with hx
  set D : ℝ := (d : ℝ) with hD
  set M : ℝ := 2 ^ b with hM
  set Bk := BkOf k' CR with hBk
  have hkf0 : 0 < kf := by rw [hkf]; exact_mod_cast Nat.factorial_pos _
  have hKR0 : 0 < KR := by rw [hKR]; exact_mod_cast KK_pos k'
  have hM0 : 0 < M := by positivity
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hx1 : 1 ≤ x := le_trans (Real.one_le_rpow one_le_two (by positivity)) (x0_bounds _ _).1
  have hell : 1 ≤ ell (k' + 2) b := by
    unfold ell; split_ifs
    · exact hb1
    · exact le_rfl
  have hBk2 : 8 * (13 + 3 * CR) ≤ Bk := by
    rw [hBk, BkOf]; have : 0 ≤ 32 * kf * KR * 2 ^ (k' + 1) := by positivity
    nlinarith
  have hBk1 : 32 * kf * KR * 2 ^ (k' + 1) ≤ Bk := by
    rw [hBk, BkOf]; nlinarith
  have hBkk : (((k' + 2 : ℕ) : ℝ)) ^ 2 ≤ Bk := by
    rw [hBk, BkOf]; have : 0 ≤ 32 * kf * KR * 2 ^ (k' + 1) := by positivity
    nlinarith
  have hBk0 : 0 ≤ Bk := by linarith
  have hΔell : Bk * ell (k' + 2) b ≤ D - x := by linarith
  have hΔ : Bk ≤ D - x := le_trans (le_mul_of_one_le_right hBk0 hell) hΔell
  set Δ := D - x with hΔdef
  have hxD : x ≤ D := by linarith
  have hD1 : 1 ≤ D := le_trans hx1 hxD
  set P := D ^ (k' + 1) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ hD1
  -- the binomial coefficient
  have hC0 := choose_ge d (k' + 2)
  rw [show k' + 2 - 1 = k' + 1 by omega] at hC0
  have hps := pow_sub_pow_ge D x (by linarith) hxD (k' + 2) (by omega)
  rw [show k' + 2 - 1 = k' + 1 by omega, x0_pow] at hps
  have hkk : ((k' + 2 : ℕ) : ℝ) * (((k' + 2 : ℕ) : ℝ) - 1) / 2 ≤ Δ / 2 := by
    have : ((k' + 2 : ℕ) : ℝ) * (((k' + 2 : ℕ) : ℝ) - 1) ≤ ((k' + 2 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    linarith
  have hC : M + Δ * P / (2 * kf) ≤ (d.choose (k' + 2) : ℝ) := by
    refine le_trans ?_ hC0
    rw [le_div_iff₀ hkf0]
    have h1 : ((k' + 2 : ℕ) : ℝ) * (((k' + 2 : ℕ) : ℝ) - 1) / 2 * P ≤ Δ / 2 * P :=
      mul_le_mul_of_nonneg_right hkk (by positivity)
    have h2 : (M + Δ * P / (2 * kf)) * kf = kf * M + Δ * P / 2 := by field_simp
    rw [h2]
    push_cast at h1 hps ⊢
    nlinarith
  -- the second summand
  have hu : (uOf k' (ckOf k') b d : ℝ) ≤ ckOf k' * 2 ^ (k' + 2) * Δ + 1 := by
    unfold uOf
    have := Nat.ceil_lt_add_one (show 0 ≤ ckOf k' * 2 ^ (k' + 2) * ((d : ℝ) - x0 (k' + 2) b) by
      have := ckOf_pos k'; have : 0 ≤ (d : ℝ) - x0 (k' + 2) b := by linarith
      positivity)
    exact this.le
  have hD2 : (D + 1) ^ (k' + 1) ≤ 2 ^ (k' + 1) * P := by
    rw [hP, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hck : ckOf k' * 2 ^ (k' + 2) * KR * 2 ^ (k' + 1) = 1 / (8 * kf) := by
    rw [ckOf, ← hkf, ← hKR]; field_simp
  have hT2 : KR * ((uOf k' (ckOf k') b d : ℝ) + 3) * (D + 1) ^ (k' + 1) ≤ Δ * P / (4 * kf) := by
    have h1 : KR * ((uOf k' (ckOf k') b d : ℝ) + 3) * (D + 1) ^ (k' + 1) ≤
        KR * (ckOf k' * 2 ^ (k' + 2) * Δ + 4) * (2 ^ (k' + 1) * P) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hKR0.le) hD2 (by positivity)
        (by have := ckOf_pos k'; have : 0 ≤ Δ := by linarith
            positivity)
    have h2 : KR * (ckOf k' * 2 ^ (k' + 2) * Δ + 4) * (2 ^ (k' + 1) * P) =
        (ckOf k' * 2 ^ (k' + 2) * KR * 2 ^ (k' + 1)) * (Δ * P) + 4 * KR * 2 ^ (k' + 1) * P := by
      ring
    have h3 : 4 * KR * 2 ^ (k' + 1) * P ≤ Δ * P / (8 * kf) := by
      rw [le_div_iff₀ (by positivity)]
      have : 32 * kf * KR * 2 ^ (k' + 1) ≤ Δ := le_trans hBk1 hΔ
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ P by linarith)
      linarith
    rw [h2, hck] at h1
    have h4 : Δ * P / (4 * kf) = 1 / (8 * kf) * (Δ * P) + Δ * P / (8 * kf) := by
      field_simp; ring
    linarith
  -- the third summand
  have hR : (3 * (b : ℝ) + 1) * m + 5 + 3 * CR ≤ Δ * P / (4 * kf) := by
    by_cases hlt : d < d1 (k' + 2) b
    · have hm : (m : ℝ) ≤ 2 * D := by
        have := hm2 hlt
        rw [hD]; exact_mod_cast this
      have h1 : (3 * (b : ℝ) + 1) * m + 5 + 3 * CR ≤ (13 + 3 * CR) * b * D := by
        have f0 : (3 * (b : ℝ) + 1) * m ≤ (3 * b + 1) * (2 * D) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
        have hbD : 1 ≤ (b : ℝ) * D := one_le_mul_of_one_le_of_one_le hb1 hD1
        have f1 : D ≤ b * D := le_mul_of_one_le_left (by linarith) hb1
        have f2 : CR ≤ CR * (b * D) := le_mul_of_one_le_right hCR hbD
        linarith
      refine h1.trans ?_
      rw [le_div_iff₀ (by positivity)]
      rcases Nat.eq_zero_or_pos k' with hk0 | hk0
      · subst hk0
        have hell2 : ell (0 + 2) b = b := by simp [ell]
        rw [hell2] at hΔell
        have hkf2 : kf = 2 := by rw [hkf]; norm_num [Nat.factorial]
        have hP2 : P = D := by rw [hP]; ring
        rw [hkf2, hP2]
        have : 8 * (13 + 3 * CR) * b ≤ Δ := le_trans (mul_le_mul_of_nonneg_right hBk2
          (by positivity)) hΔell
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ D by linarith)
        linarith
      · have hPD : D * x ≤ P := by
          rw [hP]
          calc D * x ≤ D * D := mul_le_mul_of_nonneg_left hxD (by linarith)
            _ = D ^ 2 := by ring
            _ ≤ D ^ (k' + 1) := pow_le_pow_right₀ hD1 (by omega)
        have hΔ1 : 1 ≤ Δ := by
          have : 1 ≤ Bk := by linarith
          linarith
        have hPP : P ≤ Δ * P := le_mul_of_one_le_left (by linarith) hΔ1
        have : D * (4 * kf * (13 + 3 * CR) * b) ≤ D * x :=
          mul_le_mul_of_nonneg_left hxb (by linarith)
        linarith
    · have hdeq : d = d1 (k' + 2) b := by omega
      have hm : (m : ℝ) ≤ M / (uu b ^ 40) := by
        have : (m : ℝ) ≤ capH b := by exact_mod_cast hmH
        refine this.trans ?_
        rw [capH, ← sqrt_uu]
        exact Nat.floor_le (by positivity)
      have hu0 := uu_pos hb
      have hu1 := one_le_uu hb
      have hbu : (b : ℝ) = uu b ^ 40 * uu b ^ 40 := by rw [b_uu]; ring
      have hL : (3 * (b : ℝ) + 1) * m + 5 + 3 * CR ≤ 4 * uu b ^ 40 * M + (5 + 3 * CR) := by
        have h1 : (3 * (b : ℝ) + 1) * m ≤ (4 * b) * (M / uu b ^ 40) :=
          mul_le_mul (by linarith) hm (Nat.cast_nonneg _) (by positivity)
        have h2 : (4 * (b : ℝ)) * (M / uu b ^ 40) = 4 * uu b ^ 40 * M := by
          rw [hbu]; field_simp
        linarith
      refine hL.trans ?_
      -- lower bound for `Δ P`
      have hDd : D = d1 (k' + 2) b := by rw [hD, hdeq]
      have hΔD : D / 2 ≤ Δ := by rw [hΔdef]; linarith
      have hDD1 : D1 (k' + 2) b / 2 ≤ D := by
        have := lt_d1 (k' + 2) b
        linarith
      have hDk : D1 (k' + 2) b ^ (k' + 2) / 2 ^ (k' + 2) ≤ D ^ (k' + 2) := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by linarith) hDD1 _
      rw [D1_pow _ _ (by omega), p95_uu] at hDk
      have hΔP : D ^ (k' + 2) / 2 ≤ Δ * P := by
        rw [hP, show D ^ (k' + 2) = D * D ^ (k' + 1) by ring]
        have : D / 2 * D ^ (k' + 1) ≤ Δ * D ^ (k' + 1) :=
          mul_le_mul_of_nonneg_right hΔD (by positivity)
        linarith
      have hQ : 1 / 10000 * M * uu b ^ 76 / (8 * 2 ^ (k' + 2) * kf) ≤ Δ * P / (4 * kf) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 / 10000 * M * uu b ^ 76 / 2 ^ (k' + 2) ≤ 2 * (Δ * P) := by linarith
        rw [div_le_iff₀ (by positivity)] at this
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ 4 * kf by positivity)
        linarith
      refine le_trans ?_ hQ
      have hMu : 1 ≤ M * uu b ^ 40 := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (one_le_pow₀ hu1)
      rw [le_div_iff₀ (by positivity)]
      have e1 : 1 / 10000 * M * uu b ^ 76 = (M * uu b ^ 40) * uu b ^ 36 / 10000 := by ring
      rw [e1]
      have e2 : (M * uu b ^ 40) * (160000 * 2 ^ (k' + 2) * kf * (9 + 3 * CR)) ≤
          (M * uu b ^ 40) * uu b ^ 36 := mul_le_mul_of_nonneg_left h36 (by positivity)
      set c : ℝ := 2 ^ (k' + 2) * kf with hc
      set Y : ℝ := M * uu b ^ 40 with hY
      have e3 : 0 ≤ c := by positivity
      have f1 : c ≤ c * Y := le_mul_of_one_le_right e3 hMu
      have f2 : c * CR ≤ c * CR * Y := le_mul_of_one_le_right (mul_nonneg e3 hCR) hMu
      have e4 : (4 * uu b ^ 40 * M + (5 + 3 * CR)) * (8 * 2 ^ (k' + 2) * kf) =
          32 * c * Y + 40 * c + 24 * (c * CR) := by rw [hc, hY]; ring
      have e5 : Y * (160000 * 2 ^ (k' + 2) * kf * (9 + 3 * CR)) =
          160000 * (9 * (c * Y) + 3 * (c * CR * Y)) := by rw [hc]; ring
      rw [e4]
      rw [e5] at e2
      have e6 : 0 ≤ c * Y := by positivity
      have e7 : 0 ≤ c * CR * Y := by positivity
      linarith
  have hsplit : Δ * P / (2 * kf) = Δ * P / (4 * kf) + Δ * P / (4 * kf) := by
    field_simp; ring
  linarith

/-! ### All large `b` -/

set_option maxHeartbeats 1000000 in
/-- **The regime holds for all large `b`.** -/
theorem regime_ev (k' : ℕ) (CR : ℝ) (hCR : 0 < CR) :
    ∃ b₀ : ℕ, ∀ b ≥ b₀, Regime k' CR (ckOf k') (BkOf k' CR) b := by
  set kf : ℝ := ((k' + 2).factorial : ℝ) with hkf
  set Bk := BkOf k' CR with hBk
  set A : ℝ := (KK k' : ℝ) * 2 ^ (k' + 1) with hA
  set kR : ℝ := ((k' + 2 : ℕ) : ℝ) with hkR
  have hkf1 : 1 ≤ kf := by rw [hkf]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hA0 : 0 ≤ A := by positivity
  have hBk0 : 0 < Bk := BkOf_pos k' CR hCR.le
  have hkR0 : 0 < kR := by positivity
  obtain ⟨N1, h1⟩ := ev_uu 3 10 (by norm_num)
  obtain ⟨N2, h2⟩ := ev_uu (8 * kR) 5 (by norm_num)
  obtain ⟨N3, h3⟩ := ev_uu 16384 36 (by norm_num)
  obtain ⟨N4, h4⟩ := ev_uu (160000 * 2 ^ (k' + 2) * kf * (9 + 3 * CR)) 36 (by norm_num)
  obtain ⟨N5, h5⟩ := ev_uu (16384 * CR) 76 (by norm_num)
  obtain ⟨N6, h6⟩ := ev_uu (524288 * kR ^ 2) 16 (by norm_num)
  obtain ⟨N7, h7⟩ := ev_uu (10000 * (4 * kf) ^ (k' + 2)) 76 (by norm_num)
  obtain ⟨N8, h8⟩ := ev_pow (2 * Bk + 1 + (64 * A + 64) + 4 * kf * (13 + 3 * CR)) (1 / kR)
    (by positivity)
  obtain ⟨N9, h9⟩ := ev_pow 32 (3 / 100) (by norm_num)
  obtain ⟨N10, h10⟩ := ev_pow 32768 1 one_pos
  refine ⟨max N1 (max N2 (max N3 (max N4 (max N5 (max N6 (max N7 (max N8 (max N9
    (max N10 (300 * (k' + 3))))))))))), fun b hb => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, hb300⟩ := hb
  have hb1 : 1 ≤ b := le_trans (by omega) hb300
  have g1 := h1 b b1
  have g2 := h2 b b2
  have g3 := h3 b b3
  have g4 := h4 b b4
  have g5 := h5 b b5
  have g6 := h6 b b6
  have g7 := h7 b b7
  have g8 := h8 b b8
  have g9 := h9 b b9
  have g10 := h10 b b10
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb3 : (b : ℝ) ≤ (b : ℝ) ^ 3 := by
    simpa using pow_le_pow_right₀ hbR (show 1 ≤ 3 by norm_num)
  have hb31 : (1 : ℝ) ≤ (b : ℝ) ^ 3 := one_le_pow₀ hbR
  set T := (2 : ℝ) ^ ((b : ℝ) / kR) with hT
  rw [one_div_mul_eq_div] at g8
  have hCR0 : 0 ≤ CR := hCR.le
  have hK8 : 0 ≤ 4 * kf * (13 + 3 * CR) := by positivity
  have h3core : 2 * Bk * b + 1 ≤ T := by
    refine le_trans ?_ g8
    have : 2 * Bk * b + 1 ≤ (2 * Bk + 1) * (b : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hTg : (64 * A + 64) * (b : ℝ) ^ 3 ≤ T := by
    refine le_trans ?_ g8
    nlinarith
  have hx0 := (x0_bounds (k' + 2) b).1
  have hxb : 4 * kf * (13 + 3 * CR) * b ≤ x0 (k' + 2) b := by
    refine le_trans ?_ (le_trans g8 hx0)
    have : 4 * kf * (13 + 3 * CR) * b ≤ 4 * kf * (13 + 3 * CR) * (b : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hb3 hK8
    nlinarith
  have h2core : (4 * kf) ^ (k' + 2) ≤ (1 / 10000 : ℝ) * (b : ℝ) ^ (0.95 : ℝ) := by
    rw [p95_uu]; linarith
  obtain ⟨c1, c2, c3, c4⟩ := core (k' + 2) b (by omega) hb1 Bk hBk0 h2core h3core
  have hD : T ≤ D1 (k' + 2) b := by
    have := D1_ge (k' + 2) b (by omega) h2core
    have hT0 : 0 ≤ T := by positivity
    nlinarith
  have hThalf : T ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * b) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [div_le_iff₀ hkR0]
    have : (2 : ℝ) ≤ kR := by rw [hkR]; push_cast; linarith [(Nat.cast_nonneg k' : (0 : ℝ) ≤ k')]
    have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ b / 2 by positivity)
    linarith
  have hd1half : (d1 (k' + 2) b : ℝ) ≤ b * (2 : ℝ) ^ ((1 / 2 : ℝ) * b) :=
    c3.trans (mul_le_mul_of_nonneg_left hThalf (by positivity))
  have hrem : 2 * (b : ℝ) + 2 ≤ ((2 : ℝ) ^ b) ^ (0.55 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    have : (2 : ℝ) ^ ((3 / 100 : ℝ) * b) ≤ (2 : ℝ) ^ ((b : ℝ) * 0.55) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    nlinarith
  have hM : 32768 * uu b ^ 4 ≤ (2 : ℝ) ^ b := by
    rw [one_mul, Real.rpow_natCast 2 b] at g10
    have hu4 : uu b ^ 4 ≤ (b : ℝ) ^ 3 := by
      rw [b_uu] at hb3 ⊢
      have hu1 := one_le_uu hb1
      calc uu b ^ 4 ≤ uu b ^ 80 := pow_le_pow_right₀ hu1 (by norm_num)
        _ ≤ (uu b ^ 80) ^ 3 := hb3
    linarith
  have heta := f_heta (k' := k') hb1 g2
  refine
    { hb := by omega
      hck := (ckOf_pos k').le
      hβ := f_hβ g1
      hγ0 := f_gam0 b
      hγ1 := f_gam1 hb1
      fine := f_fine b
      rem := f_rem hb1 hrem
      hoef := f_hoef k' b hb1 hd1half g9
      hg := f_hg k' b (by omega) hD hTg
      hR := f_hR k' b hb300
      w32 := f_w32 hb1
      w8 := f_w8 hb1
      heta := ⟨heta.1, heta.2.trans ?_⟩
      t1 := f_t1 k' b CR hCR0 (by omega) g2 g3 g5 g6 hM
      t2 := f_t2 k' b CR hCR0 hb1 c2 c4 hxb g4 }
  rw [div_le_one (pow_pos (uu_pos hb1) 5)]
  exact one_le_pow₀ (one_le_uu hb1)

end

end Thm6S

end SelectiveLookup
