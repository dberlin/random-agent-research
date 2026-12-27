module

public import Thm12_Scales

/-! # Theorem 12: simultaneous sampling, entropy and rank thresholds -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Real Finset
noncomputable section

lemma sample_parameter {lam : ℝ} {b : ℕ} (hb : 1 ≤ (b : ℝ)) (hl : 0 < lam)
    (hu : (2 : ℝ) ^ (34 : ℕ) ≤ (b : ℝ) ^ (lam/32)) :
    ∃ q : ℕ, 1 ≤ q ∧ 2 * (b : ℝ) ^ (lam/2) ≤ (2 : ℝ) ^ (256*q) ∧
      (b : ℝ) ^ (-(lam / 16)) * 2 ^ (16*q+2) ≤ 1 := by
  let x := (b : ℝ) ^ (lam/512)
  have hx : 1 ≤ x := Real.one_le_rpow hb (by positivity)
  have hx0 : 0 < x := by linarith
  have h2 := log_pos one_lt_two
  let u := log x / log 2
  have h0 : 0 ≤ u := div_nonneg (log_nonneg hx) h2.le
  let q := ⌈u⌉₊ + 1
  have hq : 1 ≤ q := by unfold q; omega
  have hlo : x ≤ (2 : ℝ) ^ ⌈u⌉₊ := by
    rw [← log_le_log_iff hx0 (by positivity), log_pow]
    exact (div_le_iff₀ h2).mp (Nat.le_ceil u)
  have hhi : (2 : ℝ) ^ ⌈u⌉₊ ≤ x * 2 := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul hx0.ne' two_ne_zero, log_pow]
    have hh : (⌈u⌉₊ : ℝ) - 1 ≤ log x / log 2 := by
      change _ ≤ u; linarith [Nat.ceil_lt_add_one h0]
    linarith [(le_div_iff₀ h2).mp hh]
  have hp : 2 * x ≤ (2 : ℝ)^q ∧ (2 : ℝ)^q ≤ 4 * x := by
    unfold q; rw [pow_succ]; constructor <;> linarith
  have hxpow (n : ℕ) : x ^ n = (b : ℝ) ^ (lam / 512 * n) := by
    unfold x; rw [Real.rpow_mul (by positivity : 0 ≤ (b : ℝ)), Real.rpow_natCast]
  refine ⟨q,hq,?_,?_⟩
  · rw [Nat.mul_comm, pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hp.1 _)
    rw [mul_pow, hxpow, show lam / 512 * (↑(256 : ℕ) : ℝ) = lam/2 by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by decide : (256 : ℕ) ≠ 0)) (by positivity)
  · rw [Real.rpow_neg (by positivity : 0 ≤ (b : ℝ)), inv_mul_le_iff₀ (by positivity), mul_one,
      pow_add, Nat.mul_comm, pow_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp.2 _)
      (by positivity : (0 : ℝ) ≤ 2 ^ (2 : ℕ))).trans ?_
    rw [mul_pow, hxpow, show lam / 512 * (↑(16 : ℕ) : ℝ) = lam/32 by push_cast; ring,
      show lam/16 = lam/32 + lam/32 by ring, Real.rpow_add (by linarith : 0 < (b : ℝ))]
    nlinarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (b : ℝ) ^ (lam/32))]

lemma thresholds {lam Δ : ℝ} {b : ℕ} (hb : 1 ≤ (b : ℝ)) (hl : 0 < lam) (hd : 0 < Δ)
    (hbig : 8 ≤ sqrt ((2 : ℝ)^b)) (hlow : 31 / Δ ≤ (b : ℝ)^(lam/2))
    (hu : ((b : ℝ)^lam)^2 ≤ (2 : ℝ)^b) :
    let T := capH (lam/2) b
    let H := capH lam b
    2 ≤ T ∧ H ≤ T ∧ T ≤ 2^b ∧ (2 : ℝ)^b ≤ T * (2 * (b : ℝ)^(lam/2)) ∧
    8 ≤ kcut Δ b ∧ 11 * H + 12 + 2 * (2^b + 4*T) ≤ kcut Δ b * kcut Δ b := by
  intro T H
  have hb0 : 0 < (b : ℝ) := by linarith
  have hx := Real.one_le_rpow hb (by positivity : 0 ≤ lam/2)
  have hxl := Real.rpow_le_rpow_of_exponent_le hb (by linarith : lam/2 ≤ lam)
  have hs : (b : ℝ)^(lam/2) ≤ sqrt ((2 : ℝ)^b) := hxl.trans
    ((Real.le_sqrt (by positivity) (by positivity)).mpr hu)
  have hs2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2^b)
  have h4 : 4 ≤ (2 : ℝ)^b / (b : ℝ)^(lam/2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [hs, hbig, hs2]
  have ht : (2 : ℝ) ≤ T := by unfold T capH; linarith [Nat.lt_floor_add_one ((2 : ℝ)^b / (b : ℝ)^(lam/2))]
  have ht' : (T : ℝ) ≤ (2 : ℝ)^b / (b : ℝ)^(lam/2) := Nat.floor_le (by positivity)
  have hh : H ≤ T := Nat.floor_mono (div_le_div_of_nonneg_left (by positivity) (by positivity) hxl)
  have htM := ht'.trans (div_le_self (by positivity) hx)
  have hkm : (8 : ℝ) ≤ kcut Δ b := by
    have h := Nat.le_ceil ((Real.sqrt 2 + Δ / 2) * Real.sqrt ((2 : ℝ)^b))
    unfold kcut; nlinarith [sqrt2_pos]
  refine ⟨by exact_mod_cast ht,hh,by exact_mod_cast htM,?_,by exact_mod_cast hkm,?_⟩
  · rw [← mul_assoc, ← div_le_iff₀ (by positivity)]
    unfold T capH at *
    linarith [Nat.lt_floor_add_one ((2 : ℝ)^b / (b : ℝ)^(lam/2))]
  have hD : 31 * (T : ℝ) ≤ Δ * (2 : ℝ)^b := by
    have h1 := (div_le_iff₀ hd).mp hlow
    have h2 := (le_div_iff₀ (by positivity)).mp ht'
    nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T),
      mul_le_mul_of_nonneg_left h2 hd.le]
  have hsq : (2 + Δ) * (2 : ℝ)^b ≤ (kcut Δ b : ℝ) ^ 2 := by
    have hp : 2 + Δ ≤ (Real.sqrt 2 + Δ / 2)^2 := by
      nlinarith [sqrt2_pos, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    refine (mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℝ) ≤ 2^b)).trans ?_
    rw [← hs2, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hgoal : 11 * (H : ℝ) + 12 + 2 * ((2 : ℝ)^b + 4*T) ≤ (kcut Δ b : ℝ) * kcut Δ b := by
    nlinarith only [hD, hsq, ht, (Nat.cast_le (α := ℝ)).mpr hh]
  exact_mod_cast hgoal

lemma cfg_count {b B : ℕ} (D : Data b B) {lam K : ℝ} (hb : 1 ≤ (b : ℝ)) (hl : 0 < lam)
    (hK : 0 ≤ K) (hg : ((B*b : ℕ) : ℝ) + D.gatesD.card ≤ K * (2 : ℝ)^b * b)
    (hlog : 4 * (2*(lam+1) + K) * (1 + log b) ≤ (b : ℝ)^(lam/2))
    (hT : (2 : ℝ)^b ≤ capH (lam/2) b * (2 * (b : ℝ)^(lam/2))) :
    ((D.cfgs (capH lam b) (capH lam b)).card : ℝ) ≤ (2 : ℝ)^(capH (lam/2) b) := by
  let H := capH lam b
  let T := capH (lam/2) b
  let x := (b : ℝ)^lam
  let t := 1 / (x * b)
  have hb0 : 0 < (b : ℝ) := by linarith
  have hx : 1 ≤ x := Real.one_le_rpow hb hl.le
  have hx0 : 0 < x := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hx hb)
  have h1 : log (1 / t) = (lam+1) * log b := by
    unfold t x; rw [one_div_one_div, log_mul (by positivity) (by positivity), Real.log_rpow hb0]; ring
  have h2 : (((B*b : ℕ) : ℝ) + D.gatesD.card) * t ≤ K * (2 : ℝ)^b / x := by
    refine (mul_le_mul_of_nonneg_right hg ht.le).trans ?_
    unfold t; apply le_of_eq; field_simp
  have h3 : (H : ℝ) ≤ (2 : ℝ)^b / x := Nat.floor_le (by positivity)
  have h4 : 2 * (lam+1) * log b + K ≤ (b : ℝ)^(lam/2) / 4 := by
    nlinarith only [hlog, mul_nonneg hK (log_nonneg hb), hl]
  have h5 : 2 * (H : ℝ) * log (1 / t) + (((B*b : ℕ) : ℝ) + D.gatesD.card) * t ≤ T * log 2 := by
    have hy : (1 : ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    rw [h1]
    calc _ ≤ (2 * (lam+1) * log b + K) * ((2 : ℝ)^b / x) := by
          rw [add_mul _ K, ← mul_div_assoc K]
          have h6 := mul_le_mul_of_nonneg_right h3
            (mul_nonneg (by positivity : 0 ≤ lam+1) (log_nonneg hb))
          exact add_le_add (by linarith only [h6]) h2
      _ ≤ ((b : ℝ)^(lam/2) / 4) * ((2 : ℝ)^b / x) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ ≤ ((b : ℝ)^(lam/2) / 4) * (T * (2 * (b : ℝ)^(lam/2)) / x) := by gcongr
      _ = T * (1/2 : ℝ) := by
        have he : x = (b : ℝ)^(lam/2) * (b : ℝ)^(lam/2) := by
          rw [← Real.rpow_add hb0, add_halves]
        rw [he]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hy (by positivity)
  refine (D.card_cfgs_le H H t ht ht1).trans ?_
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    log_exp, log_exp, log_pow]
  change H * log (1/t) + _ + (H * log (1/t) + _) ≤ (T : ℝ) * log 2
  linarith

end
end SelectiveLookup.Thm12
