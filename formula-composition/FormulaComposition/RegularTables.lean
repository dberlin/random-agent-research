module

public import FormulaComposition.DualEnergy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Finset Real

variable {X Y : Type} [Fintype X] [Fintype Y] {k u D : ℕ}

theorem prob_split {P Q E : X → Prop} (h : ∀ x, E x → P x ∨ Q x) :
    prob E ≤ prob P + prob Q := by
  classical
  unfold prob
  rw [← expUnif_add]
  apply expUnif_mono
  intro x
  by_cases he : E x
  · rcases h x he with hp | hq
    · simp [hp, he]; split <;> norm_num
    · simp [hq, he]; split <;> norm_num
  · simp only [ite_eq_right he]; split <;> split <;> norm_num

theorem prob_coord [Nonempty X] (i : Fin k) (P : X → Prop) :
    prob (fun R : Fin k → X => P (R i)) = prob P := by
  classical
  let f (j : Fin k) (v : X) : ℝ := if j = i then (if P v then 1 else 0) else 1
  have h (R : Fin k → X) : (if P (R i) then (1 : ℝ) else 0) = ∏ j, f j (R j) := by simp [f]
  rw [prob]
  simp_rw [h]
  rw [expUnif_pi f, prod_eq_single i]
  · simp [f, prob]
  · intro j _ hj; simp [f, hj, expUnif_const]
  · simp

theorem two_pow_real_le_exp {x : ℝ} (hx : 0 ≤ x) : (2 : ℝ) ^ x ≤ exp x := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), exp_le_exp]
  exact mul_le_of_le_one_left hx (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

theorem regular_tail {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hd : δ * k ≤ D)
    (hn : 1 ≤ (δ / 8) ^ 2 * (2 : ℝ) ^ u)
    (hk : (k : ℝ) ≤ (2 : ℝ) ^ ((δ / 8) ^ 2 / 2 * (2 : ℝ) ^ u)) :
    prob (fun R : Tables k (Bits u) => ¬ Regular D R) ≤ exp (-((δ / 8) ^ 2 / 2) * 2 ^ u) := by
  have hc : (Fintype.card (Bits u) : ℝ) = 2 ^ u := by simp [Bits]
  let P (r : Bits u → Bool) := 4 * (δ / 8) < |bias r|
  have ht : prob P ≤ exp (-((δ / 8) ^ 2 * 2 ^ u)) := by
    rw [← hc]
    exact bias_tail (by positivity) (by rwa [hc])
  have hu := prob_union univ (fun i : Fin k => fun R : Tables k (Bits u) => P (R i))
    _ (fun i _ => (prob_coord i P).trans_le ht)
  refine le_trans (prob_mono ?_) (hu.trans ?_)
  · intro R hbad
    by_contra hgood
    apply hbad
    apply regular_of_bias hδ.le h1 hd
    intro i
    have hh : ¬ P (R i) := fun hi => hgood ⟨i, mem_univ _, hi⟩
    unfold P at hh; linarith
  · rw [card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_right (hk.trans (two_pow_real_le_exp (by positivity)))
      (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]; linarith

end FormulaComposition.Smooth
