module

public import FormulaComposition.DualKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Finset Real

variable {X Ω : Type} [Fintype X] [Nonempty X] [Fintype Ω]

/-- A one-table Laplace estimate. The first table can be arbitrary. -/
def RowBound (sample : Ω → X → Bool) (a : ℝ) : Prop :=
  ∀ r : X → Bool, expUnif (fun w => exp (a * Fintype.card X * |cov r (sample w)|)) ≤
    exp (4 * a ^ 2 * Fintype.card X)

theorem bias_le_one (r : X → Bool) : |bias r| ≤ 1 := by
  refine (abs_expUnif_le _).trans ?_
  simp [expUnif_const]

theorem cov_linear (r s : X → Bool) :
    cov r s = expUnif (fun x => centered r x * boolSign (s x)) := by
  have h (x : X) : centered r x * centered s x =
      centered r x * boolSign (s x) + (-bias s) * centered r x := by
    unfold centered; ring
  simp only [cov, overlap, h, expUnif_add, expUnif_mul, centered_zero, mul_zero, add_zero]

theorem cov_square (r : X → Bool) : cov r r = 1 - bias r ^ 2 := by
  have h (x : X) : centered r x * boolSign (r x) =
      1 + (-bias r) * boolSign (r x) := by
    unfold centered; cases r x <;> norm_num [boolSign] <;> ring
  rw [cov_linear]
  simp only [h, expUnif_add, expUnif_const, expUnif_mul]
  change 1 + -bias r * bias r = _
  ring

variable [DecidableEq X]

private theorem laplace (f : X → ℝ) (hf : ∀ x, |f x| ≤ 2) (a : ℝ) :
    expUnif (fun s : X → Bool => exp (a * Fintype.card X *
      expUnif (fun x => f x * boolSign (s x)))) ≤ exp (2 * a ^ 2 * Fintype.card X) := by
  let g (x : X) (b : Bool) := exp (a * f x * boolSign b)
  have h (x : X) : expUnif (g x) ≤ exp (2 * a ^ 2) := by
    have he : expUnif (g x) = cosh (a * f x) := by
      simp [g, expUnif, boolSign, cosh_eq, add_comm]
    rw [he]
    refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
    have hs := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    rw [sq_abs] at hs
    rw [mul_pow]; nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
  have he (s : X → Bool) : exp (a * Fintype.card X *
      expUnif (fun x => f x * boolSign (s x))) = ∏ i, g i (s i) := by
    have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    unfold expUnif g
    rw [mul_assoc, mul_div_cancel₀ _ hc, mul_sum, exp_sum]
    exact prod_congr rfl fun i _ => by rw [mul_assoc]
  simp_rw [he]
  rw [expUnif_pi g]
  refine (prod_le_prod₀ (g := fun _ => exp (2 * a ^ 2))
    (fun i _ => expUnif_nonneg fun _ => (exp_pos _).le) (fun i _ => h i)).trans ?_
  rw [prod_const, card_univ, ← exp_nat_mul, mul_comm (Fintype.card X : ℝ)]

theorem abs_laplace (f : X → ℝ) (hf : ∀ x, |f x| ≤ 2) (a : ℝ) :
    expUnif (fun s : X → Bool => exp (a * Fintype.card X *
      |expUnif (fun x => f x * boolSign (s x))|)) ≤ 2 * exp (2 * a ^ 2 * Fintype.card X) := by
  let v (s : X → Bool) := expUnif (fun x => f x * boolSign (s x))
  have point (s : X → Bool) : exp (a * Fintype.card X * |v s|) ≤
      exp (a * Fintype.card X * v s) + exp (-a * Fintype.card X * v s) := by
    rcases le_total 0 (v s) with h | h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, neg_mul, neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
  refine (expUnif_mono point).trans ?_
  rw [expUnif_add, two_mul]
  refine add_le_add (laplace f hf a) ?_
  simpa only [neg_sq] using laplace f hf (-a)

theorem cov_laplace (r : X → Bool) (a : ℝ) :
    expUnif (fun s : X → Bool => exp (a * Fintype.card X * |cov r s|)) ≤
      2 * exp (2 * a ^ 2 * Fintype.card X) := by
  simp_rw [cov_linear]
  apply abs_laplace (centered r)
  intro x
  exact (abs_sub (boolSign (r x)) (bias r)).trans (by rw [abs_boolSign]; linarith [bias_le_one r])

theorem uniform_rowBound {a : ℝ} (hn : 1 ≤ a ^ 2 * Fintype.card X) :
    RowBound (X := X) id a := by
  intro r
  refine (cov_laplace r a).trans ?_
  refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp (2 * a ^ 2 * Fintype.card X) by
    linarith [add_one_le_exp (2 * a ^ 2 * Fintype.card X)]) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]; linarith

theorem bias_tail {a : ℝ} (ha : 0 < a) (hn : 1 ≤ a ^ 2 * Fintype.card X) :
    prob (fun r : X → Bool => 4 * a < |bias r|) ≤ exp (-(a ^ 2 * Fintype.card X)) := by
  classical
  let n := (Fintype.card X : ℝ)
  have h := abs_laplace (X := X) (fun _ => 1) (fun _ => by norm_num) a
  simp only [one_mul] at h
  apply le_of_mul_le_mul_left _ (exp_pos (4 * a ^ 2 * n))
  rw [prob, ← expUnif_mul]
  refine le_trans (expUnif_mono ?_) (h.trans ?_)
  · intro r
    split
    · next hr =>
      rw [mul_one, exp_le_exp]
      change 4 * a ^ 2 * n ≤ a * n * |bias r|
      have hp : 0 ≤ a * n := by unfold n; positivity
      linarith [mul_le_mul_of_nonneg_left hr.le hp]
    · rw [mul_zero]; exact (exp_pos _).le
  · refine le_trans (mul_le_mul_of_nonneg_right (show 2 ≤ exp (a ^ 2 * Fintype.card X) by
      linarith [add_one_le_exp (a ^ 2 * Fintype.card X)]) (exp_pos _).le) ?_
    rw [← exp_add, ← exp_add, exp_le_exp]; unfold n; linarith

end FormulaComposition.Smooth
