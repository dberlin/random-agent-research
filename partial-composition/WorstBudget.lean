module

public import WorstTilt
public import LinearCapacity

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Real

lemma dimensions {N : ℕ} (large : 16 ≤ depth N) :
    65536 ≤ labels N ∧ 128 * labels N ≤ groups N := by
  refine ⟨?_,(group_bound large).1⟩
  have h : 2^16 ≤ Nat.log 2 N := Nat.pow_le_of_le_log
    (by intro h; simp [h,depth] at large) large
  have u : N ≤ 2^labels N := (Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N)
  exact h.trans ((Nat.log_mono_right u).trans_eq (Nat.log_pow (by decide : 1 < 2) _))

private lemma small_budget {m k : ℝ} (hm : 65536 ≤ m) (hk : 128*m ≤ k) :
    m*(exp (-k*(9/500)^2/2) + exp (-k*(-9/500)^2/2)) ≤ 1/2 := by
  have kp : 0 < k := by linarith
  have grow : 4*m ≤ exp (k/7000) := by
    have h : k/14000 ≤ exp (k/14000) := by linarith only [add_one_le_exp (k/14000)]
    calc
      _ ≤ (k/14000)^2 := by nlinarith [mul_nonneg kp.le (show 0 ≤ k-8388608 by linarith)]
      _ ≤ exp (k/14000)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e : exp (-k*(9/500)^2/2) ≤ (exp (k/7000))⁻¹ := by
    rw [← exp_neg,Real.exp_le_exp]; linarith
  rw [neg_div,neg_sq]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add e e) (show 0 ≤ m by linarith))
  rw [← two_mul,← mul_assoc,← div_eq_mul_inv]
  exact (div_le_iff₀ (exp_pos _)).mpr (by linarith only [grow])

private lemma big_budget {m k : ℕ} (hm : (65536:ℝ) ≤ m) (hk : 128*(m:ℝ) ≤ k) :
    (2:ℝ)^m * exp (-(k:ℝ)*(109/1000)^2/2) < 1/2 := by
  rw [show (2:ℝ)^m = exp (m*log 2) by rw [exp_nat_mul,exp_log (by norm_num)],
    ← exp_add,show (1:ℝ)/2 = exp (-log 2) by rw [exp_neg,exp_log (by norm_num),one_div],
    Real.exp_lt_exp]
  linarith only [hm,hk,Real.log_two_lt_d9,mul_le_mul_of_nonneg_left
    Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) m)]

theorem budget_lt_one {m k : ℕ} (hm : 65536 ≤ m) (hk : 128*m ≤ k) :
    m*(exp (-(k:ℝ)*(9/500)^2/2) + exp (-(k:ℝ)*(-9/500)^2/2)) +
      (2:ℝ)^m * exp (-(k:ℝ)*(109/1000)^2/2) < 1 := by
  have a : (65536:ℝ) ≤ m := by exact_mod_cast hm
  have b : 128*(m:ℝ) ≤ k := by exact_mod_cast hk
  linarith only [small_budget a b,big_budget a b]

end PartialComposition.Secret.Linear.Worst
