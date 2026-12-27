module

public import FormulaComposition.SpectralRows
public import FormulaComposition.PhaseTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Finset Real

variable {X Y Ω : Type} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Ω] [Nonempty Ω]
  {k D : ℕ} {B a : ℝ}

private def dup (f : Y → ℝ) (p : Y × Y) := f p.1 * f p.2

private theorem dup_pair (f g : Y → ℝ) : overlap (dup f) (dup g) = overlap f g ^ 2 := by
  unfold overlap expUnif dup
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_pow, sq, sq, sum_mul]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

private theorem small_gap (d : ℝ) (hd : 1 ≤ d) :
    exp (-5 * d) ≤ (exp (-d) ^ 2) ^ 2 - exp (-6 * d) := by
  have he : exp (-6 * d) ≤ exp (-5 * d) := exp_le_exp.mpr (by linarith)
  have h : 2 * exp (-5 * d) ≤ exp (-4 * d) := by
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ exp d by linarith [add_one_le_exp d])
      (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]; linarith
  rw [← exp_nat_mul, ← exp_nat_mul]
  push_cast
  rw [show 2 * (2 * -d) = -4 * d by ring]
  linarith

/-- Tensor-square the tests before applying Johnson's inequality. This
allows the rare contribution from every support to be summed with its own
Fourier weight, even if the number of blocks is arbitrarily large. -/
theorem spectral_tail {sample : Ω → X → Bool} (hr : RowBound sample a) (ha : 0 < a)
    (hB : 0 ≤ B) (hb : 8 * a = exp (-(2 * B + 6) - 1)) (hd : 1 ≤ D)
    (hn : 2 * B + 6 ≤ a ^ 2 * Fintype.card X)
    (G : (Fin k → Ω) → (Fin k → X) → ℝ) (hg : ∀ w, Spectral D B (draw sample w) (G w))
    (χ : (Fin k → X) → ℝ) (hχ : ∀ x, |χ x| = 1) :
    prob (fun w => exp (-(D : ℝ)) < |overlap χ (G w)|) ≤
      exp (-(a ^ 2 * D) * Fintype.card X) := by
  classical
  let L := univ.filter fun w => exp (-(D : ℝ)) < |overlap χ (G w)|
  let M := (Fintype.card (Fin k → Ω) : ℝ)
  let N := (Fintype.card X : ℝ)
  let U := exp (B * D) ^ 2 * (M * exp (-(4 * a ^ 2 * N) * D))
  have hp : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hgap := small_gap D (by exact_mod_cast hd)
  have hpos := (exp_pos _).trans_le hgap
  have hrow (w : Fin k → Ω) : ∑ v ∈ L, |overlap (dup (G w)) (dup (G v))| ≤
      U + L.card * exp (-6 * D) := by
    simp_rw [dup_pair, show ∀ x : ℝ, |x ^ 2| = x ^ 2 from fun x => abs_of_nonneg (sq_nonneg x)]
    refine (spectral_rows hr ha hB hb G hg (hg w) L).trans ?_
    rw [mul_add, add_comm]
    refine add_le_add le_rfl ?_
    rw [mul_left_comm, ← exp_nat_mul, ← exp_add]
    push_cast
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
  have hj := johnson_list L (fun w => dup (G w)) (dup χ) (by simp [dup, abs_mul, hχ])
    (sq_nonneg _) (sub_pos.mp hpos) (show 0 ≤ U by unfold U; positivity)
    (fun w hw => by
      rw [dup_pair, abs_of_nonneg (sq_nonneg _), ← sq_abs (overlap χ (G w))]
      exact pow_le_pow_left₀ (exp_pos _).le (mem_filter.mp hw).2.le 2) (fun w _ => hrow w)
  rw [prob_eq_count, div_le_iff₀ hp]
  refine hj.trans ?_
  rw [div_le_iff₀ hpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap (by positivity))
  change U ≤ exp (-(a ^ 2 * D) * N) * M * exp (-5 * D)
  unfold U
  rw [mul_left_comm, mul_comm _ M, mul_assoc M, ← exp_nat_mul, ← exp_add, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply exp_le_exp.mpr
  push_cast
  unfold N
  linarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) D),
    mul_nonneg hB (Nat.cast_nonneg (α := ℝ) D), Nat.cast_nonneg (α := ℝ) D]

end FormulaComposition.Smooth
