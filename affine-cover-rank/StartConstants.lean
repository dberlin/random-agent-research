import Ratio

namespace AffineCoverRank.Flats

open Real Finset
noncomputable section

theorem start_constants {n : ℕ} {s r δ : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hd : 0 < δ) (h1 : δ ≤ 1) :
    let ℓ := logb 2 (1 / δ)
    let w := ⌈logb 2 (8 * s / δ)⌉₊
    let τ := δ ^ 2 * 2 ^ n / (128 * s)
    let M := ⌊2 ^ w * (2 ^ n * r / τ)⌋₊
    1 ≤ w ∧ (2 : ℝ) ^ n ≤ 2 ^ w * (δ * 2 ^ n / (8 * s)) ∧ 1 ≤ M ∧
      logb 2 M + 2 * (w : ℝ) ≤ (3 * (4 + ℓ) + 7 + 2 * ℓ) * logb 2 (2 * s * r) := by
  intro ℓ w τ M
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hinv : 1 ≤ 1 / δ := (le_div_iff₀ hd).mpr (by simpa using h1)
  have hℓ : 0 ≤ ℓ := logb_nonneg (by norm_num) hinv
  have hls : 0 ≤ logb 2 s := logb_nonneg (by norm_num) hs
  have hlr : 0 ≤ logb 2 r := logb_nonneg (by norm_num) hr
  have two : logb 2 2 = 1 := logb_self_eq_one (by norm_num)
  have hwidth : logb 2 (8 * s / δ) = 3 + logb 2 s + ℓ := by
    rw [show 8 * s / δ = 2 ^ 3 * s * (1 / δ) by ring,
      logb_mul (by positivity) (by positivity), logb_mul (by norm_num) hs0.ne', logb_pow, two]
    norm_num [ℓ]
  have hwlo : logb 2 (8 * s / δ) ≤ (w : ℝ) := Nat.le_ceil _
  have hwpos : 1 ≤ logb 2 (8 * s / δ) := by rw [hwidth]; linarith
  have hw : 1 ≤ w := by exact_mod_cast hwpos.trans hwlo
  have hpow : 8 * s / δ ≤ (2 : ℝ) ^ w := by
    rw [← rpow_natCast, ← logb_le_iff_le_rpow (by norm_num) (by positivity)]
    exact hwlo
  have hratio : 2 ^ n * r / τ = 2 ^ 7 * s * r * (1 / δ) ^ 2 := by
    unfold τ
    field_simp
    ring
  have hM : 1 ≤ M := by
    apply Nat.le_floor
    rw [Nat.cast_one, hratio]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hs) hr) (one_le_pow₀ hinv))
  refine ⟨hw, ?_, hM, ?_⟩
  · calc (2 : ℝ) ^ n = 8 * s / δ * (δ * 2 ^ n / (8 * s)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  · have hwup : (w : ℝ) < logb 2 (8 * s / δ) + 1 :=
      Nat.ceil_lt_add_one (zero_le_one.trans hwpos)
    have hMpos : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M from hM)
    have hfloor : (M : ℝ) ≤ 2 ^ w * (2 ^ n * r / τ) := Nat.floor_le (by unfold τ; positivity)
    have hlog := logb_le_logb_of_le (b := 2) (by norm_num) hMpos hfloor
    rw [hratio, logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) hr0.ne', logb_mul (by norm_num) hs0.ne',
      logb_pow, logb_pow, logb_pow, two] at hlog
    norm_num only [mul_one] at hlog
    rw [logb_mul (by positivity) hr0.ne', logb_mul (by norm_num) hs0.ne', two]
    unfold ℓ at *
    linarith only [hlog, hwup, hwidth, hls, hlr, mul_nonneg hℓ hls, mul_nonneg hℓ hlr]

end
end AffineCoverRank.Flats
