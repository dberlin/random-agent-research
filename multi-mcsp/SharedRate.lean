module

public import SharedFinite

@[expose] public section
noncomputable section
namespace Multi.OracleReplay
open Multi.AdjacentReversal Multi.AdjacentReversal.Histogram Multi.LadderRounding

/-- Real-valued comparison scales in Theorem 12. -/
def probeLimit (n : ℕ) := (n:ℝ)^((1:ℝ)/4) / (Real.logb 2 n)^((3:ℝ)/2)

def priceLimit (n b p : ℕ) := (b:ℝ) / ((p:ℝ) * Real.logb 2 n)

theorem charge_le {n : ℕ} (big : 1100 ≤ n) :
    (charge n:ℝ) ≤ 60000000 * Real.sqrt n * (Real.logb 2 n)^2 := by
  let m := probeExp n
  have six : (if probeExtra n then 6 else 0) ≤ 6 := by split <;> omega
  have low : 262 ≤ probeRows n := by unfold probeRows; omega
  have high : probeRows n + 6 ≤ n := by unfold probeRows; omega
  have hm : 2 ≤ m := leastGridExp_ge_two (by omega)
  have grid : 4*4^m ≤ probeRows n := leastGridExp_four_mul_le low
  have sqr : 4^m * 4^m < 16*n :=
    (leastGridExp_sq_lt (probeRows n) (by change 1 ≤ m; omega)).trans_le (Nat.mul_le_mul_left _ high)
  have log : (m:ℝ) ≤ Real.logb 2 n := by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by positivity : (0:ℝ) < n)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) m).trans
      (show 4^m ≤ n by omega))
  have root := Real.sq_sqrt (Nat.cast_nonneg n)
  have side : (4:ℝ)^m ≤ 4 * Real.sqrt n := by
    have h : ((4:ℝ)^m)^2 < 16 * n := by rw [sq]; exact_mod_cast sqr
    nlinarith [Real.sqrt_nonneg (n:ℝ)]
  have root1 : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  have one := log_one (show 2 ≤ n by omega)
  have width : (m:ℝ)+1 ≤ 2*Real.logb 2 n := by linarith
  have lg : 2*(m:ℝ)+1 ≤ 3*Real.logb 2 n := by linarith
  have lp : 0 ≤ Real.logb 2 n := by linarith
  rw [charge,card_gridBit]
  push_cast
  change 3500000 * (4:ℝ)^m * (m+1:ℝ)^2 + 1536*(2*(m:ℝ)+1) ≤ _
  calc
    _ ≤ 3500000 * (4 * Real.sqrt n) * (2*Real.logb 2 n)^2 + 1536*(3*Real.logb 2 n) := by gcongr
    _ ≤ 3500000 * (4 * Real.sqrt n) * (2*Real.logb 2 n)^2 +
        1536*(3*(Real.sqrt n * (Real.logb 2 n)^2)) := by
      have t : Real.logb 2 n ≤ Real.sqrt n * (Real.logb 2 n)^2 :=
        (show Real.logb 2 n ≤ (Real.logb 2 n)^2 by nlinarith).trans
          (le_mul_of_one_le_left (by positivity) root1)
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (sq_nonneg (Real.logb 2 n))]

private theorem balance {n : ℕ} (hn : 2 ≤ n) :
    (probeLimit n)^2 * Real.sqrt n * (Real.logb 2 n)^2 * Real.logb 2 n = n := by
  have np : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have lp : 0 < Real.logb 2 n := lt_of_lt_of_le zero_lt_one (log_one hn)
  rw [probeLimit,div_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast np.le,
    ← Real.rpow_mul_natCast lp.le]
  push_cast
  have top : (n:ℝ)^((1:ℝ)/4*2) * (n:ℝ)^((1:ℝ)/2) = n := by
    rw [← Real.rpow_add np,show (1:ℝ)/4*2+1/2 = 1 by norm_num,Real.rpow_one]
  have bot : (Real.logb 2 n)^((3:ℝ)/2*2) = (Real.logb 2 n)^3 := by
    rw [show (3:ℝ)/2*2 = (3:ℕ) by norm_num,Real.rpow_natCast]
  rw [div_mul_eq_mul_div,top,bot]
  field_simp

theorem probe_expense {n b p : ℕ} {c δ : ℝ} (big : 1100 ≤ n) (hp : 1 ≤ p) (hc : 0 < c)
    (linear : c*n ≤ b) (bound : (p:ℝ) ≤ δ*probeLimit n) :
    (p:ℝ)*charge n ≤ (60000000*δ^2/c)*priceLimit n b p := by
  have lp : 0 < Real.logb 2 n := lt_of_lt_of_le zero_lt_one (log_one (by omega : 2 ≤ n))
  have pp : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  rw [priceLimit,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ = (p:ℝ)^2 * charge n * Real.logb 2 n := by ring
    _ ≤ (δ*probeLimit n)^2 * (60000000 * Real.sqrt n * (Real.logb 2 n)^2) * Real.logb 2 n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ pp.le bound 2)
        (charge_le big) (Nat.cast_nonneg _) (sq_nonneg _)) lp.le
    _ = 60000000*δ^2*((probeLimit n)^2 * Real.sqrt n * (Real.logb 2 n)^2 * Real.logb 2 n) := by ring
    _ = 60000000*δ^2/c*(c*n) := by rw [balance (by omega : 2 ≤ n)]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left linear (by positivity)

end Multi.OracleReplay
