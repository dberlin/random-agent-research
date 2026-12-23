import Bound
import TableDecay

/-! # The four-thirds lower bound for exact real thresholds -/
namespace WiredThresholds
open Finset Filter Real
open scoped BigOperators
noncomputable section

def decayRate (d : ℕ) : ℝ := fifthGap / (6144 * (1 + 4 * d))
def decayLoss : ℝ := 1 + 3 * log 384

lemma decayRate_pos (d : ℕ) : 0 < decayRate d := div_pos fifthGap_pos (by positivity)
lemma decayLoss_pos : 0 < decayLoss := by
  unfold decayLoss
  have := log_pos (show (1:ℝ) < 384 by norm_num)
  positivity

private lemma coloring_loss {m W t : ℝ} (hm : 1 ≤ m) (hw' : W ≤ m ^ 2)
    (ht : 1 ≤ t) {B r : ℕ} (hB : t * exp (rootLog m) ≤ B) (hr : 3 * rootLog m ≤ r) :
    W * (t / B) ^ r < 1 := by
  have hm' : 0 < m := by linarith
  have ht' : 0 < t := by linarith
  have hb : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB
  have hD : 0 ≤ rootLog m := sqrt_nonneg _
  have he : t / B ≤ exp (-rootLog m) := by
    rw [exp_neg, div_le_iff₀ hb, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
    exact hB
  calc
    _ ≤ m ^ 2 * exp (-rootLog m) ^ r := by gcongr
    _ = m ^ 2 / exp (r * rootLog m) := by
      rw [← exp_nat_mul, mul_neg, exp_neg, div_eq_mul_inv]
    _ < 1 := by
      rw [div_lt_one (by positivity)]
      calc
        m ^ 2 < (m + 2) ^ 3 := by nlinarith [pow_le_pow_right₀ hm (show 2 ≤ (3:ℕ) by decide)]
        _ = exp (3 * rootLog m ^ 2) := by
          rw [rootLog_sq hm, show (3 : ℝ) = ((3:ℕ) : ℝ) by norm_num, exp_nat_mul,
            exp_log (by positivity)]
        _ ≤ _ := by rw [exp_le_exp]; nlinarith [mul_le_mul_of_nonneg_right hr hD]

private lemma normalized_loss {m W t : ℝ} {d B r : ℕ} (hm : 1 ≤ m) (hw : 0 ≤ W)
    (ht : t = 1 + 4 * d * W / m) (hb : (B:ℝ) ≤ t * exp (rootLog m) + 1)
    (hB : 0 < B) (hr : (r:ℝ) ≤ 3 * rootLog m + 1) :
    decayRate d * exp (-decayLoss * rootLog m) * m ^ 2 / (m + W) ≤
      fifthGap * m / (8 * B * 384 ^ r) := by
  have hm' : 0 < m := by linarith
  have hD : 0 ≤ rootLog m := sqrt_nonneg _
  have ht' : 1 ≤ t := by rw [ht]; exact le_add_of_nonneg_right (by positivity)
  have he : 1 ≤ t * exp (rootLog m) := one_le_mul_of_one_le_of_one_le ht' (one_le_exp hD)
  have ht'' : 0 < t := by linarith
  have hlog : 0 < log 384 := log_pos (by norm_num)
  have hpow : (384:ℝ) ^ r ≤ 384 * exp (3 * rootLog m * log 384) := by
    calc
      _ = exp (r * log 384) := by rw [exp_nat_mul, exp_log (by norm_num)]
      _ ≤ exp ((3 * rootLog m + 1) * log 384) := by gcongr
      _ = _ := by rw [add_mul, one_mul, exp_add, exp_log (by norm_num), mul_comm]
  have htm : m * t ≤ (1 + 4 * d) * (m + W) := by
    rw [ht, mul_add, mul_one, mul_div_cancel₀ _ hm'.ne']
    nlinarith [mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) hm'.le]
  have hcost : m * B * (384 : ℝ) ^ r ≤
      768 * (1 + 4 * d) * (m + W) * exp (decayLoss * rootLog m) := by
    calc
      _ ≤ m * (2 * (t * exp (rootLog m))) * (384 * exp (3 * rootLog m * log 384)) := by
        gcongr; linarith
      _ = 768 * (m * t) * exp (decayLoss * rootLog m) := by
        rw [decayLoss, show (1 + 3 * log 384) * rootLog m = rootLog m + 3 * rootLog m * log 384
          by ring, exp_add]
        ring
      _ ≤ 768 * ((1 + 4 * d) * (m + W)) * exp (decayLoss * rootLog m) := by gcongr
      _ = _ := by ring
  have hgap := fifthGap_pos
  rw [decayRate, neg_mul, exp_neg]
  field_simp
  linarith

/-- Weighted decay for the actual joint modes. No assumed phase estimate. -/
theorem wired_fifth {d : ℕ} (hd : 1 ≤ d) : FifthEstimate d (exp 1) (decayRate d) decayLoss := by
  intro Y L _ _ _ N P F hF hm hL A w hw
  let m : ℝ := Fintype.card Y
  let W : ℝ := portRead P
  have hm' : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ Fintype.card Y from hm)
  have hm0 : 0 < m := by linarith
  have hw0 : 0 ≤ W := Nat.cast_nonneg _
  by_cases hW : W ≤ m ^ 2
  · let t := 1 + 4 * d * W / m
    let B := ⌈t * exp (rootLog m)⌉₊
    let r := ⌈3 * rootLog m⌉₊
    have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
    have ht' : 0 < t := by linarith
    have hB : 0 < B := Nat.ceil_pos.mpr (by positivity)
    have hD : 0 ≤ rootLog m := sqrt_nonneg _
    have small := coloring_loss hm' hW ht (Nat.le_ceil _ : t * exp (rootLog m) ≤ B)
      (Nat.le_ceil _ : 3 * rootLog m ≤ r)
    refine (table_decay P F hF hm hd hL A w hw hB rfl small).trans ?_
    have loss := normalized_loss (d := d) (t := t) (r := r) hm' hw0 rfl
      (Nat.ceil_lt_add_one (by positivity)).le hB (Nat.ceil_lt_add_one (by positivity)).le
    rw [← exp_add, exp_le_exp]
    change -(fifthGap * m / (8 * B * 384 ^ r)) ≤
      1 + -(decayRate d * exp (-decayLoss * rootLog m) * m ^ 2 / (m + W))
    linarith
  · have unit (y : Bits Y) : ‖productPhase P F y‖ = 1 := by
      unfold productPhase
      rw [norm_prod]
      exact prod_eq_one fun j _ => sixth_unit (hF _ _)
    refine le_trans (b := (1:ℝ)) ?_ ?_
    · refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun y _ => ?_)
      rw [norm_mul, norm_mul, unit, AddChar.norm_apply, mul_one, mul_one]; exact hw _
    have hc : decayRate d ≤ 1 := by
      rw [decayRate, div_le_iff₀ (by positivity)]
      linarith [fifthGap_le, Nat.cast_nonneg d (α := ℝ)]
    have he : exp (-decayLoss * rootLog m) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr decayLoss_pos.le)
        (sqrt_nonneg _))
    have hq : decayRate d * exp (-decayLoss * rootLog m) * m ^ 2 / (m + W) ≤ 1 := by
      rw [div_le_one (by positivity)]
      refine le_trans (mul_le_of_le_one_left (sq_nonneg m)
        ((mul_le_of_le_one_left (exp_pos _).le hc).trans he)) ?_
      linarith
    rw [← exp_add]
    apply one_le_exp
    change 0 ≤ 1 + -(decayRate d * exp (-decayLoss * rootLog m) * m ^ 2 / (m + W))
    linarith

/-- Theorem 1, exact MOD5. Arity is fixed; threshold weights, residue
functions, offsets, parity supports and sharing may vary with length. -/
theorem wired_four_thirds (d : ℕ) (hd : 1 ≤ d) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ W : Wiring (Fin n) d, W.Computes →
      (n : ℝ) ^ ((4 : ℝ) / 3) * exp (-B * √(log (n + 2))) ≤ W.cost :=
  wired_four_thirds_of_fifth hd (exp_pos 1) (decayRate_pos d) decayLoss_pos.le (wired_fifth hd)

end
end WiredThresholds
