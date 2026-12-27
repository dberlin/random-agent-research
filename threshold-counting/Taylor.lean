module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace ThresholdCounting
open Finset

/-- Only the correctness statement needs the embedding into `ℂ`. -/
noncomputable def phaseValue (z : ℚ × ℚ) : ℂ := z.1 + (z.2 : ℂ) * Complex.I

/-- After `n` iterations, the sum of terms `0,...,n-1` and the next term.
Multiplication by `i*x` uses a quarter turn and a rational scaling. -/
def imagSeries (x : ℚ) : ℕ → (ℚ × ℚ) × (ℚ × ℚ)
  | 0 => ((0, 0), (1, 0))
  | n+1 =>
    let (s, t) := imagSeries x n
    let a := x / (n+1)
    ((s.1 + t.1, s.2 + t.2), (-t.2 * a, t.1 * a))

lemma imagSeries_eq (x : ℚ) (n : ℕ) :
    phaseValue (imagSeries x n).1 = ∑ m ∈ range n, (Complex.I * x) ^ m / m.factorial ∧
    phaseValue (imagSeries x n).2 = (Complex.I * x) ^ n / n.factorial := by
  induction n with
  | zero => simp [phaseValue, imagSeries]
  | succ n ih =>
    rw [imagSeries, sum_range_succ, ← ih.1, ← ih.2, pow_succ, Nat.factorial_succ]
    constructor
    · simp only [phaseValue, Rat.cast_add]; ring
    · have h : phaseValue (imagSeries x n).2 * (Complex.I * x) / (n+1) =
          (Complex.I * x) ^ n * (Complex.I * x) / ↑((n+1) * n.factorial) := by
        rw [ih.2, Nat.cast_mul, div_eq_mul_inv _ ((_ : ℂ) * _), mul_inv]
        push_cast; ring
      refine Eq.trans ?_ h
      simp only [phaseValue, Rat.cast_mul, Rat.cast_neg, Rat.cast_div, Rat.cast_add,
        Rat.cast_one, Rat.cast_natCast]
      ring_nf
      rw [Complex.I_sq]
      ring

/-- The fixed offset pays for the initial terms where the geometric ratio
is large. After index 64 the inequality is preserved by each step. -/
lemma factorial_ge_fourteen_pow {n : ℕ} (hn : 64 ≤ n) : 14 ^ n ≤ n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

/-- `p+64` terms, as in the counting algorithm. -/
def imagTaylor (p : ℕ) (x : ℚ) : ℚ × ℚ := (imagSeries x (p+64)).1

theorem imagTaylor_error (p : ℕ) (x : ℚ) (hx : |(x : ℝ)| ≤ 7) :
    ‖Complex.exp (Complex.I * x) - phaseValue (imagTaylor p x)‖ ≤ (1 / 2 : ℝ) ^ (p+4) := by
  let n := p + 64
  have hn : 64 ≤ n := by omega
  have h : ‖Complex.I * x‖ ≤ 7 := by
    rwa [Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_ratCast]
  have hr : ‖Complex.I * x‖ / n.succ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity), Nat.cast_succ]
    linarith [show (64 : ℝ) ≤ n by exact_mod_cast hn]
  have hf : ‖Complex.I * x‖ ^ n / n.factorial ≤ (1 / 2 : ℝ) ^ n := by
    rw [div_pow, one_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (by positivity), one_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) (by linarith : ‖Complex.I * x‖ * 2 ≤ 14) n).trans
      (by exact_mod_cast factorial_ge_fourteen_pow hn)
  rw [imagTaylor, (imagSeries_eq x n).1]
  refine (Complex.exp_bound' hr).trans ((mul_le_mul_of_nonneg_right hf (by norm_num)).trans ?_)
  unfold n
  rw [pow_add, pow_add]
  linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) p]
end ThresholdCounting
