module

public import Fourier

@[expose] public section

namespace ThresholdCounting
noncomputable section
open Finset

/-- Odd frequency indexed by its position `i`, in turns; the period is `2H`. -/
def oddTurn (H i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / (2 * H)

def divisor (H : ℕ) (x : ℝ) := (H : ℂ) * (1 - turn (-x))

def wave (H : ℕ) (s : ℤ) (x : ℝ) := (divisor H x)⁻¹ * turn (x * s)

lemma turn_half : turn (1 / 2) = -1 := by
  unfold turn; push_cast
  rw [show (1 : ℂ) / 2 * (2 * (Real.pi : ℂ) * Complex.I) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

lemma odd_translate {H : ℕ} (h : 0 < H) (i : ℕ) : turn (oddTurn H i * H) = -1 := by
  rw [show oddTurn H i * H = 1 / 2 + i by unfold oddTurn; field_simp; ring,
    turn_add, turn_nat, mul_one, turn_half]

private lemma odd_coeff {H : ℕ} (h : 0 < H) (i : ℕ) :
    coeff H (fun j => turn (-(oddTurn H 0 * j))) i = 2 * (divisor H (oddTurn H i))⁻¹ := by
  let x := oddTurn H i
  have hneg : turn (-x) ^ H = -1 := by
    rw [← turn_mul_nat, neg_mul]
    have t := turn_add (-(x * H)) (x * H)
    rw [neg_add_cancel, turn_zero, show turn (x * H) = -1 from odd_translate h i] at t
    linear_combination t
  have hn : turn (-x) ≠ 1 := by intro he; rw [he, one_pow] at hneg; norm_num at hneg
  have e (j : ℕ) : turn (-(oddTurn H 0 * j)) * turn (-((i : ℝ) * j / H)) = turn (-x) ^ j := by
    rw [← turn_add, ← turn_mul_nat]; apply congrArg turn; unfold x oddTurn; push_cast; ring
  unfold coeff divisor
  simp_rw [e]
  have z : (∑ j ∈ range H, turn (-x) ^ j) = 2 / (1 - turn (-x)) := by
    rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hn))]
    have t := geom_sum_mul (turn (-x)) H
    rw [hneg] at t; linear_combination -t
  rw [z]; unfold x; rw [mul_inv]; ring

private lemma odd_nonnegative {H j : ℕ} (hj : j < H) :
    (∑ i ∈ range H, wave H j (oddTurn H i)) = 1 / 2 := by
  have h : 0 < H := by omega
  have t := congrArg (· * turn (oddTurn H 0 * j)) (invert (m := H)
    (fun k => turn (-(oddTurn H 0 * k))) hj)
  rw [← turn_add, neg_add_cancel, turn_zero, sum_mul] at t
  have e (i : ℕ) : coeff H (fun k => turn (-(oddTurn H 0 * k))) i * turn ((i : ℝ) * j / H) *
      turn (oddTurn H 0 * j) = 2 * wave H j (oddTurn H i) := by
    rw [odd_coeff h, mul_assoc, ← turn_add, wave, Int.cast_natCast,
      show (i : ℝ) * j / H + oddTurn H 0 * j = oddTurn H i * j by unfold oddTurn; push_cast; ring]
    ring
  simp_rw [e, ← mul_sum] at t
  linear_combination -t / 2

lemma odd_signed {H : ℕ} (s : ℤ) (hs : |s| < H) :
    (∑ i ∈ range H, wave H s (oddTurn H i)) = if 0 ≤ s then 1 / 2 else -(1 / 2) := by
  rw [abs_lt] at hs
  split
  next hp => simpa [Int.toNat_of_nonneg hp] using odd_nonnegative (show s.toNat < H by omega)
  next hn =>
    have hp : 0 ≤ s + H := by omega
    have h : 0 < H := by omega
    have t := odd_nonnegative (show (s + H).toNat < H by omega)
    rw [Int.toNat_of_nonneg hp] at t
    have e (i : ℕ) : wave H (s + H) (oddTurn H i) = -wave H s (oddTurn H i) := by
      unfold wave; rw [Int.cast_add, Int.cast_natCast, mul_add, turn_add, odd_translate h]; ring
    simp_rw [e, sum_neg_distrib] at t
    exact neg_eq_iff_eq_neg.mp t

lemma wave_wrap (H : ℕ) (s : ℤ) (x : ℝ) : wave H s (1 - x) = wave H s (-x) := by
  unfold wave divisor
  rw [show -(1-x) = x + ((-1 : ℤ) : ℝ) by push_cast; ring, turn_period,
    show (1-x) * s = (-x) * s + s by ring, turn_period, neg_neg]

lemma wave_split (T : ℕ) (s : ℤ) :
    (∑ i ∈ range (2*T), wave (2*T) s (oddTurn (2*T) i)) =
    (∑ i ∈ range T, wave (2*T) s (oddTurn (2*T) i)) +
    (∑ i ∈ range T, wave (2*T) s (-oddTurn (2*T) i)) := by
  conv_lhs => arg 1; rw [two_mul]
  rw [sum_range_add, ← sum_range_reflect (fun i => wave (2*T) s (oddTurn (2*T) (T+i)))]
  refine congrArg (_ + ·) (sum_congr rfl fun i hi => ?_)
  have h := mem_range.mp hi
  rw [show oddTurn (2*T) (T + (T-1-i)) = 1 - oddTurn (2*T) i by
    unfold oddTurn; rw [Nat.cast_add, Nat.cast_sub (by omega : i ≤ T-1), Nat.cast_sub (by omega : 1 ≤ T)]
    push_cast; have ht : 0 < T := by omega
    field_simp; ring, wave_wrap]

/-- Widths are stored as `b+2`; index zero is the singleton at frequency one. -/
def start : ℕ → ℕ | 0 => 0 | i+1 => 2^i
def len : ℕ → ℕ | 0 => 1 | i+1 => 2^i

lemma len_pos (i : ℕ) : 0 < len i := by cases i <;> simp [len]

lemma endpoint (i : ℕ) : start i + len i = 2^i := by
  cases i <;> simp [start, len, pow_succ, mul_two]

lemma dyadic_sum (f : ℕ → ℂ) (b : ℕ) :
    (∑ i : Fin (b+1), ∑ j ∈ range (len i.val), f (start i.val+j)) = ∑ i ∈ range (2^b), f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (len i), f (start i+j))]
  induction b with
  | zero => simp [start, len]
  | succ b ih => rw [sum_range_succ, ih, pow_succ, mul_two, sum_range_add]; rfl

end
end ThresholdCounting
