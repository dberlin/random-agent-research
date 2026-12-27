module

public import FormulaComposition.Covariance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.RandomOuter

open Real Finset

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {k : ℕ}

private theorem sign_tail (f : X → ℝ) (hf : ∀ x, |f x| ≤ 2) (a : ℝ) (ha : 0 < a) :
    prob (fun h : X → Bool => 4 * a < |overlap f (fun z => boolSign (h z))|) ≤
      2 * exp (-(2 * a ^ 2 * Fintype.card X)) := by
  classical
  let N := (Fintype.card X : ℝ)
  apply le_of_mul_le_mul_left _ (exp_pos (4 * a ^ 2 * N))
  rw [prob, ← expUnif_mul]
  refine le_trans (expUnif_mono ?_) ((abs_laplace f hf a).trans ?_)
  · intro h
    split
    · next ht =>
      rw [mul_one, exp_le_exp]
      change 4 * a ^ 2 * N ≤ a * N * |overlap f (fun z => boolSign (h z))|
      have hp : 0 ≤ a * N := by unfold N; positivity
      linarith [mul_le_mul_of_nonneg_left ht.le hp]
    · rw [mul_zero]; exact (exp_pos _).le
  · rw [mul_left_comm, ← exp_add]; unfold N; apply le_of_eq; congr 2; ring

noncomputable def lowCut (k : ℕ) := exp (-(k : ℝ) / 1000)
noncomputable def exceptional (k : ℕ) := exp (-((2 : ℝ) ^ (0.98 * (k : ℝ))))
noncomputable def cost (k : ℕ) := 2 * exp (-(2 * (exp (-(k : ℝ) / 500) / 4) ^ 2 * (2 : ℝ) ^ k))

theorem weighted_sign_tail (f : Bits k → ℝ) (hf : ∀ z, |f z| ≤ exp ((k : ℝ) / 1000)) :
    prob (fun h : Bits k → Bool => lowCut k < |overlap f (fun z => boolSign (h z))|) ≤ cost k := by
  let a := exp (-(k : ℝ) / 500) / 4
  let g := fun z => lowCut k * f z
  have hg (z) : |g z| ≤ 2 := by
    rw [show g z = _ from rfl, abs_mul, abs_of_pos (show 0 < lowCut k from exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hf z) (exp_pos _).le).trans ?_
    rw [← exp_add, show -(k : ℝ) / 1000 + k / 1000 = 0 by ring, exp_zero]; norm_num
  have ht := sign_tail g hg a (by unfold a; positivity)
  rw [show (Fintype.card (Bits k) : ℝ) = 2 ^ k by simp [Bits]] at ht
  refine le_trans (prob_mono ?_) ht
  intro h hh
  have he : 4 * a = lowCut k * lowCut k := by
    unfold a lowCut
    rw [← exp_add, show -(k : ℝ) / 1000 + -k / 1000 = -k / 500 by ring]; ring
  unfold g
  rw [overlap_scale, abs_mul, abs_of_pos (show 0 < lowCut k from exp_pos _), he]
  exact mul_lt_mul_of_pos_left hh (exp_pos _)

theorem all_support_cost (hk : 10000 ≤ k) :
    (Fintype.card (Finset (Fin k)) : ℝ) * cost k ≤ exceptional k := by
  have hk' : (10000 : ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₁ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  let A := log 2 * (0.98 * k)
  have hA : (k : ℝ) / 4 ≤ A := by unfold A; nlinarith
  have he : 64 * exp A ≤ (2 : ℝ) ^ k * exp (-(k : ℝ) / 500) ^ 2 := by
    have hp : 64 ≤ exp (5 : ℝ) := by
      have hh : 64 = exp (6 * log 2) := by
        rw [show (6 : ℝ) = (↑(6 : ℕ)) by norm_num, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hh, exp_le_exp]; linarith [log_two_lt_d9]
    refine (mul_le_mul_of_nonneg_right hp (exp_pos _).le).trans ?_
    rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]
    push_cast; unfold A; nlinarith
  have hcard : (Fintype.card (Finset (Fin k)) : ℝ) = exp (k * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]; simp
  rw [hcard, cost, exceptional, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← mul_assoc]
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  change _ ≤ -exp A
  nlinarith [add_one_le_exp A]

end FormulaComposition.Smooth.RandomOuter
