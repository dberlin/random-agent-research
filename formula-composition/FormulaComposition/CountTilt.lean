module

public import FormulaComposition.CountSeven
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Count

open Real Finset Filter
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {k u m : ℕ}

/-- Tilt by an arbitrary integer multiple of the table size. The optimizing
multiple for the last pair cap increases as the saving approaches zero. -/
def penalty (m : ℕ) := exp (-2 * m) - log 2

omit [Nonempty X] in
private theorem tilt (m : ℕ) (a : ℝ) (ha : a = 1 ∨ a = -1) :
    expUnif (fun r : X → Bool => exp (∑ x, (m : ℝ) * (a * boolSign (r x) - 1))) ≤
      exp (Fintype.card X * penalty m) := by
  have h : expUnif (fun b => exp ((m : ℝ) * (a * boolSign b - 1))) ≤ exp (penalty m) := by
    rw [penalty, exp_sub, exp_log (by norm_num)]
    rcases ha with rfl | rfl <;> norm_num [expUnif, Fintype.sum_bool, boolSign] <;>
      rw [mul_comm (m : ℝ) 2] <;> linarith [add_one_le_exp (exp (-(2 * (m : ℝ))))]
  simp_rw [exp_sum]
  rw [expUnif_pi (fun _ : X => fun b => exp ((m : ℝ) * (a * boolSign b - 1))),
    prod_const, card_univ, exp_nat_mul]
  exact pow_le_pow_left₀ (expUnif_nonneg fun _ => (exp_pos _).le) h _

omit [DecidableEq X] in
private theorem tilt_point (m : ℕ) (r : X → Bool) (a : ℝ) (ha : |bias r| = a * bias r) :
    |bias r| ^ (m * Fintype.card X) ≤ exp (∑ x, (m : ℝ) * (a * boolSign (r x) - 1)) := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine (pow_le_pow_left₀ (abs_nonneg _) (show |bias r| ≤ exp (|bias r| - 1) by
    linarith [add_one_le_exp (|bias r| - 1)]) _).trans (le_of_eq ?_)
  rw [← exp_nat_mul, Nat.cast_mul, ha, bias, expUnif, ← Finset.mul_sum, sum_sub_distrib,
    ← Finset.mul_sum, sum_const, card_univ, nsmul_eq_mul]
  congr 1; field_simp

theorem bias_even_moment (m : ℕ) :
    expUnif (fun r : X → Bool => |bias r| ^ (m * Fintype.card X)) ≤
      2 * exp (Fintype.card X * penalty m) := by
  let f (a : ℝ) (r : X → Bool) := exp (∑ x, (m : ℝ) * (a * boolSign (r x) - 1))
  have hh (r : X → Bool) : |bias r| ^ (m * Fintype.card X) ≤ f 1 r + f (-1) r := by
    rcases le_total 0 (bias r) with h | h
    · exact (tilt_point m r 1 (by rw [abs_of_nonneg h, one_mul])).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    · exact (tilt_point m r (-1) (by rw [abs_of_nonpos h, neg_one_mul])).trans
        (le_add_of_nonneg_left (exp_pos _).le)
  refine (expUnif_mono hh).trans ?_
  rw [expUnif_add, two_mul]
  exact add_le_add (tilt m 1 (.inl rfl)) (tilt m (-1) (.inr rfl))

def corr (R : Tables k X) (g : (Fin k → X) → ℝ) := expUnif (fun x => g x * xorSign R x)

theorem tilt_moment (hm : Even (m * Fintype.card X))
    (g : (Fin k → X) → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    expUnif (fun R : Tables k X => |corr R g| ^ (m * Fintype.card X)) ≤
      (2 * exp (Fintype.card X * penalty m)) ^ k := by
  unfold corr
  simp_rw [hm.pow_abs]
  refine (xor_moment_contraction _ g hg).trans ?_
  have he (R : Tables k X) : expUnif (xorSign R) ^ (m * Fintype.card X) =
      ∏ j, |bias (R j)| ^ (m * Fintype.card X) := by
    unfold xorSign
    rw [← hm.pow_abs, expUnif_pi (fun j x => boolSign (R j x)), abs_prod, prod_pow]
    rfl
  simp_rw [he]
  rw [expUnif_iid k (fun r : X → Bool => |bias r| ^ (m * Fintype.card X))]
  exact pow_le_pow_left₀ (expUnif_nonneg fun _ => by positivity) (bias_even_moment m) _

theorem tilt_tail (m : ℕ) (z : ℝ) (hu : 1 ≤ u) (g : Input k u → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    prob (fun R : Tables k (Bits u) => exp (-z) < |corr R g|) ≤
      exp (k * log 2 + ((k : ℝ) * penalty m + m * z) * 2 ^ u) := by
  have hc : Fintype.card (Bits u) = 2 ^ u := by simp [Bits]
  have hm : Even (m * Fintype.card (Bits u)) := by
    rw [hc, ← Nat.sub_add_cancel hu, pow_succ, ← mul_assoc]
    exact even_two.mul_left _
  refine (prob_moment (fun R => |corr R g|) (fun _ => abs_nonneg _)
    _ _ (exp_pos (-z))).trans ((div_le_div_of_nonneg_right (tilt_moment hm g hg) (by positivity)).trans ?_)
  have h2 : (2 : ℝ) * exp (Fintype.card (Bits u) * penalty m) =
      exp (log 2 + Fintype.card (Bits u) * penalty m) := by rw [exp_add, exp_log (by norm_num)]
  rw [h2, ← exp_nat_mul, ← exp_nat_mul, ← exp_sub, hc]
  push_cast; exact le_of_eq (by congr 1; ring)

end
end FormulaComposition.Count

#print axioms FormulaComposition.Count.tilt_tail
