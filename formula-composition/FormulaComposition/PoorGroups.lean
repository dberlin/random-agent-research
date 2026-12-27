module

public import FormulaComposition.PartitionLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Blocks

open Real Finset
open scoped Classical

variable {s u : ℕ} {L a : ℝ}

theorem missing_bit (u : ℕ) : prob (fun r : Bits u → Bool => ¬Function.Surjective r) ≤
    2 * exp (-(log 2) * (2 : ℝ) ^ u) := by
  let P (b : Bool) (r : Bits u → Bool) := r = fun _ => b
  have hp (b : Bool) : prob (P b) ≤ exp (-(log 2) * (2 : ℝ) ^ u) := by
    have he : exp (-(log 2) * (2 : ℝ) ^ u) = 1 / (2 : ℝ) ^ (2 ^ u : ℕ) := by
      rw [neg_mul, exp_neg, mul_comm, show (2 : ℝ) ^ u = ((2 ^ u : ℕ) : ℝ) by simp,
        exp_nat_mul, exp_log (by norm_num), one_div]
    rw [he]
    unfold prob expUnif
    rw [sum_eq_single (fun _ : Bits u => b)]
    · simp [P, Bits]
    · intro r _ hr
      simp [P, hr]
    · simp
  have hu := prob_union univ P _ (fun b _ => hp b)
  rw [card_univ, Fintype.card_bool, Nat.cast_ofNat] at hu
  refine le_trans (prob_mono ?_) hu
  intro r hr
  unfold Function.Surjective at hr
  push Not at hr
  obtain ⟨b, hb⟩ := hr
  refine ⟨!b, mem_univ _, funext fun x => ?_⟩
  have hh := hb x
  cases b <;> cases h : r x <;> simp_all

theorem poor_bound (ha : 0 < a) (hu : (2 * (s : ℝ) + 1) / (min a (log 2) / 2) ≤ (2 : ℝ) ^ u)
    (he : prob (fun R : Tables s (Bits u) => Easy R L) ≤ exp (-a * 2 ^ u)) :
    prob (Poor (s := s) (u := u) L) ≤ exp (-(min a (log 2) / 2 * 2 ^ u)) := by
  let b := min a (log 2)
  have hb : 0 < b := lt_min ha (log_pos (by norm_num))
  let P (r : Bits u → Bool) := ¬Function.Surjective r
  have hx := prob_union univ (fun i : Fin s => fun R : Tables s (Bits u) => P (R i))
    _ (fun i _ => (Smooth.prob_coord i P).trans_le (missing_bit u))
  rw [card_univ, Fintype.card_fin] at hx
  have ht : prob (fun R : Tables s (Bits u) => ¬∀ i, Function.Surjective (R i)) ≤
      s * (2 * exp (-(log 2) * (2 : ℝ) ^ u)) := by
    refine le_trans (prob_mono ?_) hx
    intro R h
    push Not at h
    exact ⟨h.choose, mem_univ _, h.choose_spec⟩
  have h1 : exp (-a * 2 ^ u) ≤ exp (-b * 2 ^ u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (by positivity))
  have h2 : exp (-log 2 * 2 ^ u) ≤ exp (-b * 2 ^ u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (by positivity))
  have hc : 2 * s + (1 : ℝ) ≤ exp (b / 2 * 2 ^ u) := by
    have hh := (div_le_iff₀ (show 0 < b / 2 by positivity)).mp hu
    linarith [add_one_le_exp (b / 2 * 2 ^ u)]
  refine (Smooth.prob_split (P := fun R => Easy R L)
    (Q := fun R => ¬∀ i, Function.Surjective (R i)) (fun _ h => h)).trans ?_
  refine (add_le_add (he.trans h1) (ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h2 (by norm_num)) (Nat.cast_nonneg _)))).trans ?_
  calc
    _ = (2 * s + 1) * exp (-b * 2 ^ u) := by ring
    _ ≤ exp (b / 2 * 2 ^ u) * exp (-b * 2 ^ u) := mul_le_mul_of_nonneg_right hc (exp_pos _).le
    _ = _ := by rw [← exp_add]; change exp _ = exp (-(b / 2 * 2 ^ u)); congr 1; ring

end FormulaComposition.Blocks
