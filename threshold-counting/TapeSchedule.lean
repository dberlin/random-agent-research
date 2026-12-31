module
public import TapeValidatedRun
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace ThresholdCounting.TapeConsumer.Validation
open AnsweringTape Filter

/-- Base-two logarithms, with the rational precision used by the solver. -/
noncomputable def realRate (n B p d : ℕ) : ℝ :=
  2^d * ((Real.log n + Real.log B + Real.log ((1 / eps p : ℚ) : ℝ)) / Real.log 2)

private lemma round_up {a : ℕ} (ha : 1 ≤ a) :
    (Nat.clog 2 a : ℝ) * Real.log 2 ≤ Real.log a + Real.log 2 := by
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  rcases ha.eq_or_lt with h|h
  · subst a
    have h0 : Nat.clog 2 1 = 0 := Nat.eq_zero_of_le_zero (Nat.clog_le_of_le_pow (by decide))
    simp [h0,l.le]
  have low := Nat.pow_pred_clog_lt_self 2 h
  have realLow : (2:ℝ)^(Nat.clog 2 a - 1) ≤ a := by exact_mod_cast low.le
  have u := Real.log_le_log (by positivity) realLow
  rw [Real.log_pow] at u
  have z : (Nat.clog 2 a : ℝ) ≤ ((Nat.clog 2 a - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show Nat.clog 2 a ≤ (Nat.clog 2 a - 1) + 1 by omega)
  linarith only [u,mul_le_mul_of_nonneg_right z l.le]

lemma round_rate {n B : ℕ} (p d : ℕ) (hn : 2 ≤ n) (hb : 1 ≤ B) :
    ((2^d * logs n B p : ℕ) : ℝ) ≤ 3 * realRate n B p d := by
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have x := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  have y := Real.log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast hb)
  have reci : ((1 / eps p : ℚ) : ℝ) = 2^p := by simp [eps]
  unfold realRate logs
  rw [reci,Real.log_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_add,
    mul_left_comm (3:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← mul_div_assoc,le_div_iff₀ l]
  linarith only [round_up (show 1 ≤ n by omega),round_up hb,x,y,
    mul_nonneg (Nat.cast_nonneg p) l.le]

/-- A fixed polynomial-time parsed-output printer and a polynomial-time
verifier, with arbitrary polynomially capped tape and payload lengths.
No rate assumption on the advertised width cap, or on rejected widths. -/
theorem answering_exponential {C q : ℕ} {v p d : ℕ → ℕ}
    (V : ∀ n, Verifier n (v n) q) (P : ∀ n, Printer n C (v n) q)
    (c : ∀ n, Caps (v n) (p n))
    (poly : ∀ᶠ n in atTop, (c n).L ≤ n^q)
    (rate : ∃ A : ℝ, ∀ᶠ n in atTop,
      realRate n (maxB (P n) (c n) (d n)) (p n) (d n) ≤ A * n) :
    ∃ D : ℕ, ∀ᶠ n in atTop, (execute (V n) (P n) (c n) (d n)).cost ≤ 2^(D*n) := by
  obtain ⟨A,h⟩ := rate
  refine ⟨exponent C q ⌈3*A⌉₊,?_⟩
  filter_upwards [h,poly,eventually_ge_atTop 2] with n bound len hn
  have b := round_rate (p n) (d n) hn (width_pos (P n) (c n) (d n))
  have i : 2^(d n) * logs n (maxB (P n) (c n) (d n)) (p n) ≤ ⌈3*A⌉₊ * n := by
    have r := b.trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 3)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n) :
        3 * (A * n) ≤ (⌈3*A⌉₊ : ℝ) * n))
    exact_mod_cast r
  exact (checked_tapes (V n) (P n) (c n) (d n) hn len i).2.2.2

end ThresholdCounting.TapeConsumer.Validation
