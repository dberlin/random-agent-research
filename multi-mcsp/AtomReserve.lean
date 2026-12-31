module

public import AtomSaving

@[expose] public section
namespace Multi.UnorderedGap.Atoms
open Schedule Finset

lemma tail_large {s : ℕ} (enough : 2^256 ≤ window s) : 32 ≤ tail s := by
  have positive : 0 < window s := lt_of_lt_of_le (Nat.two_pow_pos _) enough
  have h := (Nat.le_log_iff_pow_le (by decide : 1 < 2) positive.ne').mpr enough
  unfold tail
  omega

lemma early_bound {s : ℕ} (large : 32 ≤ window s) (t : 32 ≤ tail s) : early s ≤ 4*tail s := by
  have p : window s < 2^(8*tail s+8) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold tail; omega))
  have e : 2^(6*early s) ≤ window s^2 := by rw [pow_mul]; exact early_power large
  have bound := e.trans (Nat.pow_le_pow_left p.le 2)
  rw [← pow_mul 2 (8*tail s+8)] at bound
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  omega

lemma early_price {s : ℕ} (i : ℕ) (hi : i ≤ early s) (pos : 0 < early s) :
    quota s i * tail s^2 ≤ s := by
  let k := 2*Nat.clog 2 (tail s)
  have nonzero : 0 < window s ^ 2 / k := by
    by_contra! low
    have eq : window s ^ 2 / k = 0 := Nat.eq_zero_of_le_zero low
    change 0 < Nat.log 64 (window s ^ 2 / k) at pos
    rw [eq,Nat.log_zero_right] at pos
    omega
  have cut := (early_cut nonzero i).mp hi
  have div : k ≤ exponent s i := by
    rw [exponent,Nat.le_div_iff_mul_le (by positivity)]
    rw [mul_comm k]
    have : 1 ≤ 64^i := Nat.one_le_pow _ _ (by decide)
    change 64^i*k ≤ window s^2 at cut
    omega
  have square : tail s^2 ≤ 2^exponent s i := by
    refine (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (tail s)) 2).trans ?_
    rw [← pow_mul,mul_comm _ 2]
    exact Nat.pow_le_pow_right (by decide) div
  exact (Nat.mul_le_mul_left (quota s i) square).trans (Nat.div_mul_le_self ..)

lemma reserve_half {s : ℕ} (large : 32 ≤ window s) (t : 32 ≤ tail s) : 2*reserved s ≤ s := by
  have paid : reserved s * tail s^2 ≤ early s * s := by
    rw [reserved,sum_mul]
    calc
      _ ≤ ∑ _j ∈ range (early s), s := sum_le_sum fun j hj =>
        early_price _ (mem_range.mp hj) (lt_of_le_of_lt (Nat.zero_le j) (mem_range.mp hj))
      _ = _ := by simp
  have small : 2*early s ≤ tail s^2 := by
    have bound := early_bound large t
    nlinarith only [bound,t]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < tail s^2 from pow_pos (by omega) _)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 2 paid).trans (by
    rw [← mul_assoc,mul_comm s]; exact Nat.mul_le_mul_right _ small)

end Multi.UnorderedGap.Atoms
