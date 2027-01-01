module

public import PachRefineSampleLog
public import PachRefineSampleBill
public import PachRefineRates

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Real
variable {d m e ε C c η : ℝ}

lemma scale_loss (hd : 1 ≤ d) (he : 0 < e) (small : e < 1/100) (hε : e ≤ ε) :
    d*(4*d^(-2/5:ℝ))^(1/6-e) ≤ 4*d^(exponent ε) := by
  have dp := zero_lt_one.trans_le hd
  have pos : 0 ≤ 1/6-e := by linarith
  have u : (4:ℝ)^(1/6-e) ≤ 4 := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
      (show 1/6-e ≤ 1 by linarith)
  rw [mul_rpow (by norm_num) (by positivity),← rpow_mul dp.le,mul_left_comm,← rpow_one_add' dp.le (by linarith)]
  exact mul_le_mul u (rpow_le_rpow_of_exponent_le hd (by unfold exponent; linarith)) (by positivity) (by norm_num)

lemma polynomial_log (hd : 4 ≤ d) (hx : 1 ≤ log d) (absorb : 4*logPrice d ≤ d^η) :
    log (32*d^32*(d^2+1)) + 2 ≤ d^η := by
  have dp : 0 < d := by linarith
  have h : d^2+1 ≤ d^3 := by nlinarith only [hd,mul_le_mul_of_nonneg_right hd (sq_nonneg d)]
  have tail := log_le_log (show 0 < d^2+1 by positivity) h
  rw [log_pow] at tail
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  have grow := le_self_pow₀ hx (by norm_num : (4:ℕ) ≠ 0)
  push_cast at tail ⊢
  unfold logPrice at absorb
  linarith only [tail,hx,grow,absorb,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)]

lemma branch_payment (hd : 1 ≤ d) (hC : 0 < C) (he : 0 < e) (small : e < 1/100)
    (hε : e ≤ ε) (hm : 0 ≤ m) (mm : m ≤ d)
    (rise : 1/4 ≤ c*log (1/(4*d^(-2/5:ℝ)))) (paid : ℝ) :
    m/4 - 4*C*d^(exponent ε) ≤
      if -d ≤ paid then c*m*log (1/(4*d^(-2/5:ℝ))) - C*d*(4*d^(-2/5:ℝ))^(1/6-e) else 0.4*d := by
  have dp := zero_lt_one.trans_le hd
  split
  · linarith only [mul_le_mul_of_nonneg_left (scale_loss hd he small hε) hC.le,
      mul_le_mul_of_nonneg_left rise hm]
  linarith only [mm,hd,show 0 ≤ C*d^(exponent ε) by positivity]

lemma bill_exponential {k : ℕ} (hk : (k:ℝ) ≤ d) (hd : 4 ≤ d) (hx : 1 ≤ log d)
    (he : 0 < e) (small : e < 1/100) (hε : e ≤ ε) (absorb : 4*logPrice d ≤ d^(e/5))
    {G : ℝ} (gain : m/4-4*C*d^(exponent ε) ≤ G) :
    32*d^32*(d^2+1)*exp (2+(d^(exponent ε)+m/4)-(4*C+5)*d^(exponent ε)) ≤
      exp G * exp (-(d^(-(1/8):ℝ)))^k := by
  have dp : 0 < d := by linarith
  have one : 1 ≤ d := by linarith
  have poly := polynomial_log hd hx (η:=exponent ε)
    (absorb.trans (rpow_le_rpow_of_exponent_le one (by unfold exponent; linarith)))
  have trunc : (k:ℝ)*d^(-(1/8):ℝ) ≤ d^(exponent ε) := by
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    rw [← rpow_one_add' dp.le (by linarith)]
    exact rpow_le_rpow_of_exponent_le one (by unfold exponent; linarith)
  rw [← exp_nat_mul,← exp_add,← exp_log (show 0 < 32*d^32*(d^2+1) by positivity),
    ← exp_add,exp_le_exp]
  linarith only [gain,poly,trunc,rpow_pos_of_pos dp (exponent ε)]

lemma bill_retained {k : ℕ} (hd : 4 ≤ (k:ℝ)+1) (hx : 1 ≤ log ((k:ℝ)+1))
    (he : 0 < e) (small : e < 1/100) (hε : e ≤ ε)
    (absorb : 4*logPrice ((k:ℝ)+1) ≤ ((k:ℝ)+1)^(e/5)) {G : ℝ}
    (gain : m/4-4*C*((k:ℝ)+1)^(exponent ε) ≤ G) :
    let x := (k:ℝ)+1
    let β := exp (-(x^(-(1/8):ℝ)))
    totalBill x (β^k/(2*(k.factorial:ℝ))) (ballKappa (k+1)) (2*retained (4*C+5) ε k)
      (x^(exponent ε)+m/4) ≤ exp G := by
  intro x β
  apply bill_at_retention (k:=k) (A:=4*C+5) (η:=exponent ε) (b:=β) (exp_pos _) _
  exact bill_exponential (by simp) hd hx he small hε absorb gain

end PachSelection.Refine
