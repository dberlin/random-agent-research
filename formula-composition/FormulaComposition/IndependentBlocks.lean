module

public import FormulaComposition.BlockRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

namespace FormulaComposition.Blocks

open Finset Real

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X]

theorem mean_equiv (e : A ≃ B) (f : A → ℝ) (g : B → ℝ) (h : ∀ a, f a = g (e a)) :
    expUnif f = expUnif g := by
  rw [expUnif, expUnif, Fintype.card_congr e, Fintype.sum_equiv e _ _ h]

theorem mean_pair (f : A × B → ℝ) :
    expUnif f = expUnif (fun a => expUnif (fun b => f (a, b))) := by
  unfold expUnif
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm (Fintype.card B : ℝ)]

/-- Resampling an arbitrary injection into the index set preserves the law
of an independent uniform array. -/
theorem mean_subarray [DecidableEq A] [DecidableEq B] [Nonempty X] (e : A ↪ B) (f : (A → X) → ℝ) :
    expUnif (fun x : B → X => f (x ∘ e)) = expUnif f := by
  classical
  let swap : (B → X) × (A → X) → (B → X) × (A → X) := fun p =>
    (fun b => if h : ∃ a, e a = b then p.2 h.choose else p.1 b, p.1 ∘ e)
  have inside (p) (a : A) : (swap p).1 (e a) = p.2 a := by
    have h : ∃ i, e i = e a := ⟨a, rfl⟩
    simp only [swap, dite_eq_left h, e.injective h.choose_spec]
  have hs : Function.Involutive swap := by
    intro p
    refine Prod.ext (funext fun b => ?_) (funext fun a => inside p a)
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      exact inside (swap p) a
    · simp only [swap, dite_eq_right h]
  have he := mean_equiv (show Equiv.Perm ((B → X) × (A → X)) from ⟨swap, swap, hs, hs⟩)
    (fun p => f p.2) (fun p => f (p.1 ∘ e)) (fun p => congrArg f (funext (inside p)).symm)
  rw [mean_pair, mean_pair] at he
  simpa only [expUnif_const] using he.symm

variable {k m s : ℕ}

theorem mean_groups [Nonempty X] (E : Fin m × Fin s ↪ Fin k) (f : (Fin s → X) → ℝ) :
    expUnif (fun x : Fin k → X => ∏ i, f (x ∘ part E i)) = (expUnif f) ^ m := by
  let g (v : Fin m × Fin s → X) := ∏ i, f (fun j => v (i, j))
  refine (mean_subarray E g).trans ?_
  exact (mean_equiv (Equiv.curry (Fin m) (Fin s) X) g
    (fun y => ∏ i, f (y i)) (fun _ => rfl)).trans (expUnif_iid m f)

open scoped Classical

/-- Exponential moment bound for the number of failed groups. -/
theorem many_bad [Nonempty X] (E : Fin m × Fin s ↪ Fin k) (P : (Fin s → X) → Prop)
    {a : ℝ} (hp : prob P ≤ exp (-a)) (t : ℝ) (ha : 0 ≤ a) :
    prob (fun x : Fin k → X => t < ((univ.filter fun i => P (x ∘ part E i)).card : ℝ)) ≤
      exp (m - a * t) := by
  classical
  let w (y : Fin s → X) := if P y then exp a else 1
  have hmean : expUnif w ≤ exp 1 := by
    calc
      _ ≤ expUnif (fun y => 1 + exp a * if P y then 1 else 0) := by
        apply expUnif_mono
        intro y
        by_cases h : P y <;> simp [w, h]
      _ = 1 + exp a * prob P := by
        rw [expUnif_add, expUnif_const, expUnif_mul]
        rfl
      _ ≤ 1 + exp a * exp (-a) := by gcongr
      _ ≤ _ := by rw [← exp_add, add_neg_cancel, exp_zero]; linarith [add_one_le_exp (1 : ℝ)]
  have he (x : Fin k → X) : ∏ i, w (x ∘ part E i) =
      exp (a * ((univ.filter fun i => P (x ∘ part E i)).card : ℝ)) := by
    simp only [w, ← prod_filter, prod_const, ← exp_nat_mul, mul_comm]
  rw [exp_sub, le_div_iff₀ (exp_pos _), mul_comm, prob, ← expUnif_mul]
  calc
    _ ≤ expUnif (fun x : Fin k → X => ∏ i, w (x ∘ part E i)) := by
      apply expUnif_mono
      intro x
      rw [he]
      split
      · next h => rw [mul_one]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left h.le ha)
      · rw [mul_zero]; exact (exp_pos _).le
    _ ≤ _ := by
      rw [mean_groups E w]
      simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀
        (expUnif_nonneg (f := w) (fun y => by unfold w; split <;> positivity)) hmean m

end FormulaComposition.Blocks
