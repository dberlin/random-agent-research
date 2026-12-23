import Strong

namespace AffineCoverRank.Flats
open Real
noncomputable section

theorem mask_budget {L : ℝ} {w t M : ℕ} (hL : 8 ≤ L) (hw : 2 ≤ w) (wh : (w : ℝ) ≤ L)
    (ht : (t : ℝ) * w ≤ 8 * L) (hm : 1 ≤ M) :
    let p := logb 2 (2 * L)
    logb 2 (((1 + 2^w * (2 * (t * w))) * M : ℕ) : ℝ) + 2 * ((w / 2 : ℕ) : ℝ) +
      6 * p * logb 2 ((w / 2 : ℕ) : ℝ) ≤ logb 2 M + 2 * (w : ℝ) + 6 * p * logb 2 w := by
  intro p
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hscale : 1 ≤ 2 * L := by linarith only [wh, show (2 : ℝ) ≤ w by exact_mod_cast hw]
  have hp : 0 ≤ p := logb_nonneg hbase hscale
  have hpoly : 1 + 16 * L ≤ (2 * L)^6 := by
    calc
      _ ≤ (2 * L)^2 := by nlinarith only [hL, sq_nonneg (L - 8)]
      _ ≤ _ := pow_le_pow_right₀ hscale (by decide)
  have hfactor : 1 + (2 : ℝ)^w * (2 * (t * (w : ℝ))) ≤ 2^w * (2 * L)^6 := by
    calc
      _ ≤ 2^w * (1 + 16 * L) := by
        rw [mul_add, mul_one]
        exact add_le_add (one_le_pow₀ hbase.le)
          (mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)
  have hcost := logb_le_logb_of_le hbase (by positivity) hfactor
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one (by norm_num),
    logb_pow] at hcost
  have hpos : 0 < w / 2 := by omega
  have hhalf : 2 * ((w / 2 : ℕ) : ℝ) ≤ w := by exact_mod_cast (show 2 * (w / 2) ≤ w by omega)
  have hdrop := logb_le_logb_of_le hbase (by positivity) hhalf
  rw [logb_mul (by norm_num) (by positivity), logb_self_eq_one (by norm_num)] at hdrop
  have hsave := mul_le_mul_of_nonneg_left hdrop (show 0 ≤ 6 * p by positivity)
  have hM : 0 < M := hm
  push_cast
  rw [logb_mul (by positivity) (by positivity)]
  unfold p at *
  norm_num at hcost
  linarith only [hcost, hhalf, hsave]

end
end AffineCoverRank.Flats
