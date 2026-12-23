import Ratio
import Strong

namespace AffineCoverRank.Flats

open Real Finset
noncomputable section

def strongH (γ c B : ℝ) :=
  24 * Real.log (2 / γ) / γ * (c + 2 * B + 14 + logb 2 (1 / γ))

def strongF (d H B : ℝ) :=
  max (max 8 d) (max (max ((338 * H) ^ 4) (2 * H * B ^ 2)) (H * B ^ 2 * (1 + 338 * B)))

theorem compare_ratio {γ c B d : ℝ} (hg : 0 < γ) (hh : γ ≤ 1 / 2) (hc : 0 ≤ c)
    (hb : 1 ≤ B) : ratioF d (ratioC γ c B) ≤ strongF d (strongH γ c B) B := by
  have hlog : 1 ≤ log (2 / γ) := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 * 2)
      (show 2 * 2 ≤ 2 / γ from (le_div_iff₀ hg).mpr (by linarith))
    rw [log_mul (by norm_num) (by norm_num)] at h
    linarith [log_two_gt_d9]
  have ht : 0 ≤ logb 2 (1 / γ) :=
    logb_nonneg (by norm_num) ((le_div_iff₀ hg).mpr (by linarith))
  let P := c + 10 + logb 2 (1 / γ) + 2 * B
  have hp : 2 * B ≤ P := by unfold P; linarith
  have hp0 : 0 ≤ P := by linarith
  set H := strongH γ c B
  have hbase : 24 / γ * P ≤ H := by
    unfold H strongH
    apply mul_le_mul _ _ hp0 (by positivity)
    · exact div_le_div_of_nonneg_right (by linarith) hg.le
    · unfold P; linarith
  have hH : 96 * B ≤ H := calc
    96 * B = 48 * (2 * B) := by ring
    _ ≤ 24 / γ * P := mul_le_mul ((le_div_iff₀ hg).mpr (by linarith)) hp
      (by positivity) (by positivity)
    _ ≤ H := hbase
  set C := ratioC γ c B
  have hC : 0 ≤ C := by unfold C ratioC; positivity
  have hbound : 338 * C ≤ (338 * H) ^ 2 := calc
    338 * C = 338 * 2 ^ 18 * B / 24 * (24 / γ * P) := by unfold C ratioC P; ring
    _ ≤ 338 * 2 ^ 18 * B / 24 * H := by gcongr
    _ ≤ 338 ^ 2 * H * H := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = _ := by ring
  have hsq : (338 * C) ^ 2 ≤ (338 * H) ^ 4 := by
    rw [show (338 * H) ^ 4 = ((338 * H) ^ 2) ^ 2 by ring]; gcongr
  have hlin : 339 * C ≤ (338 * H) ^ 4 := by
    have hlarge : 2 ≤ (338 * H) ^ 2 := by nlinarith [sq_nonneg (338 * H - 1)]
    linarith [mul_le_mul_of_nonneg_right hlarge (sq_nonneg (338 * H))]
  exact max_le_max le_rfl ((max_le hsq hlin).trans (le_max_of_le_left (le_max_left _ _)))

theorem piece_price {s r C L : ℝ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hC : 0 < C) (hl : 1 ≤ L)
    (cap : s ≤ C * L) :
    logb 2 (2 * s * r) ≤ (2 + logb 2 (max 1 C)) * logb 2 (2 + r) + 3 * sqrt L := by
  have htwo : logb 2 2 = 1 := logb_self_eq_one (by norm_num)
  have hR : 1 ≤ logb 2 (2 + r) := by
    rw [← htwo]; exact logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hr' := logb_le_logb_of_le (b := 2) (by norm_num) (show 0 < r by linarith)
    (show r ≤ 2 + r by linarith)
  have ht := logb_nonneg (by norm_num : (1 : ℝ) < 2) (le_max_left 1 C)
  have hs' := logb_le_logb_of_le (b := 2) (by norm_num) (show 0 < s by linarith) cap
  rw [logb_mul (by positivity) (by positivity)] at hs'
  have hmax := logb_le_logb_of_le (b := 2) (by norm_num) hC (le_max_right 1 C)
  have hroot : 1 ≤ sqrt L := by simpa using sqrt_le_sqrt hl
  have hL : logb 2 L ≤ 2 * sqrt L := by
    calc logb 2 L = logb 2 (sqrt L * sqrt L) := by rw [mul_self_sqrt (by linarith)]
      _ ≤ _ := by rw [logb_mul (by positivity) (by positivity)]; linarith [logb_le_self hroot]
  rw [logb_mul (by positivity) (by positivity), logb_mul (by norm_num) (by positivity), htwo]
  linarith [mul_le_mul_of_nonneg_left hR ht]

end
end AffineCoverRank.Flats
