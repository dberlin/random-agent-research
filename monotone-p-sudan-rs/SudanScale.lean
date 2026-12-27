module
public import SudanField
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
open Real
namespace Sudan

def start (C : ℕ) := 4^(max 16 (384*C))
def rate (N : ℕ) := √(√(N : ℝ)) / √(log N)
def factor (C : ℕ) := √(3072 * (C : ℝ))

theorem fourth (n : ℕ) (hn : 16 ≤ n) : n^4 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    have hm : (n+1)^4*16^4 ≤ (17*n)^4 := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at hm
    omega

structure Large (C N : ℕ) : Prop where
  c : 1 < C
  n : 4 ≤ N
  w : 16 ≤ bits N
  wc : 384*C ≤ bits N
  lb : bits N ≤ width C N
  low : (width C N)^2 * (384*C*bits N) ≤ order N
  high : order N < (width C N + 1)^2 * (384*C*bits N)

theorem eventually_large {C N : ℕ} (hc : 1 < C) (hn : start C ≤ N) : Large C N := by
  have hN : N ≠ 0 := (lt_of_lt_of_le (by unfold start; positivity) hn).ne'
  have h : max 16 (384*C) ≤ bits N := (Nat.le_log_iff_pow_le (by decide) hN).mpr hn
  obtain ⟨a,b⟩ := max_le_iff.mp h
  have hn4 : 4 ≤ N := by
    have e : 4^1 ≤ N := (Nat.le_log_iff_pow_le (by decide : 1 < 4) hN).mp (by change 1 ≤ bits N; omega)
    simpa using e
  have hp : 0 < 384*C*bits N := by positivity
  refine ⟨hc,hn4,a,b,?_,(Nat.le_div_iff_mul_le hp).mp (Nat.sqrt_le' _),
    (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_sqrt' _)⟩
  rw [width,Nat.le_sqrt',Nat.le_div_iff_mul_le hp]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (bits N) b)).trans
    (by rw [order]; convert fourth _ a using 1; ring)

namespace Large
variable {C N : ℕ} (h : Large C N)
include h

theorem wide : 16 ≤ width C N := h.w.trans h.lb

theorem room : 384 * width C N ≤ order N := by
  have hc := h.c
  have hw := h.w
  have e : 384 ≤ 384*C*bits N := by nlinarith
  have i := h.wide
  exact le_trans (by nlinarith [Nat.mul_le_mul_right (width C N ^ 2) e]) h.low

theorem logQ : 1 ≤ log (order N) ∧ log (order N) ≤ (bits N : ℝ) := by
  have hn : (16:ℝ) ≤ bits N := by exact_mod_cast h.w
  rw [order,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  constructor <;> nlinarith [log_two_gt_d9, log_two_lt_d9]

theorem logN : (bits N : ℝ) ≤ log N := by
  have hn : 0 < N := by have := h.n; omega
  have hl : ((order N:ℝ)^2) ≤ N := by exact_mod_cast (dimension hn).1
  have le := log_le_log (by unfold order; positivity) hl
  rw [log_pow,order,Nat.cast_pow,Nat.cast_ofNat,log_pow] at le
  nlinarith [log_two_gt_d9,Nat.cast_nonneg (α := ℝ) (bits N)]

theorem scale : 384*(C:ℝ)*(width C N:ℝ)^2*log (order N) ≤ order N := by
  have low : (width C N:ℝ)^2*(384*C*bits N) ≤ order N := by exact_mod_cast h.low
  refine (mul_le_mul_of_nonneg_left h.logQ.2 (by positivity : 0 ≤ 384*(C:ℝ)*(width C N:ℝ)^2)).trans ?_
  linarith

theorem upper : (order N : ℝ) ≤ 1536 * (C:ℝ) * (width C N:ℝ)^2 * bits N := by
  have large : (16:ℝ) ≤ width C N := by exact_mod_cast h.wide
  have hi : (order N:ℝ) < ((width C N:ℝ)+1)^2 * (384*C*bits N) := by exact_mod_cast h.high
  refine hi.le.trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith : (width C N:ℝ)+1 ≤ 2*width C N) 2)
    (by positivity)).trans_eq ?_)
  ring

theorem cap : (order N:ℝ) ≤ (12*width C N)^4 := by
  have hc : (C:ℝ) ≤ width C N := by exact_mod_cast (show C ≤ width C N by have := h.wc; have := h.lb; omega)
  have hw : (bits N:ℝ) ≤ width C N := by exact_mod_cast h.lb
  refine h.upper.trans ?_
  calc
    _ ≤ 1536 * (width C N:ℝ) * (width C N:ℝ)^2 * width C N := by gcongr
    _ ≤ _ := by ring_nf; gcongr; norm_num

theorem rate_le : rate N ≤ factor C * width C N := by
  have hn : 0 < N := by have := h.n; omega
  have hp : 0 < log N := lt_of_lt_of_le (by have := h.w; positivity) h.logN
  have hd : (N : ℝ) < 4 * (order N:ℝ)^2 := by exact_mod_cast (dimension hn).2
  have hs : √(N:ℝ) ≤ 2 * order N := by
    rw [sqrt_le_iff]; exact ⟨by positivity,by nlinarith⟩
  have la := h.upper.trans (mul_le_mul_of_nonneg_left h.logN (by positivity))
  rw [rate,div_le_iff₀ (sqrt_pos.mpr hp),sqrt_le_iff]
  refine ⟨by unfold factor; positivity, ?_⟩
  rw [mul_pow,mul_pow,factor,sq_sqrt (by positivity),sq_sqrt hp.le]
  linarith

theorem rare_le : 2*exp (-((order N:ℝ)*log (order N))/8) ≤ 1/(16*width C N) := by
  have h1 := h.wide
  have h2 : 384*(width C N:ℝ) ≤ order N := by exact_mod_cast h.room
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity),one_mul]
  refine le_trans ?_ (add_one_le_exp _)
  nlinarith [h.logQ.1,Nat.cast_nonneg (α := ℝ) (order N)]

end Large
end Sudan
