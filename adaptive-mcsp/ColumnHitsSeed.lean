module

public import SpliceModel
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace AdaptiveMCSP
open Finset

abbrev ColumnWord (t : ℕ) := Fin t → Bool
abbrev ColumnChoice (L t : ℕ) := Fin L × ColumnWord t
abbrev ColumnRow (G L t : ℕ) := Fin G → ColumnChoice L t
abbrev ColumnMarks (G L : ℕ) := Finset (Fin G × Fin L)
abbrev ColumnLabel (t : ℕ) := {a : ColumnWord t // ∃ i, a i = true}

variable {G L t : ℕ}

/-- The selected mask's character, multiplying signs just on the word's support. -/
def columnSign (a m : ColumnWord t) : ℤ := ∏ i, if a i then sign (m i) else 1

private theorem columnSign_cases (a m : ColumnWord t) :
    columnSign a m = 1 ∨ columnSign a m = -1 := by
  unfold columnSign
  generalize (univ : Finset (Fin t)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    rcases ih with h | h <;> rw [h] <;> cases a i <;> cases m i <;> simp [sign]

/-- Cancellation at a single true bit makes the mask exactly fair. -/
theorem columnSign_fair (a : ColumnLabel t) :
    (∑ m : ColumnWord t, if columnSign a.val m = 1 then (1 : ℝ) else 0) =
      2 ^ t / 2 := by
  have hz : ∑ m : ColumnWord t, (columnSign a.val m : ℝ) = 0 := by
    let f (i : Fin t) (b : Bool) : ℝ := if a.val i then (sign b : ℝ) else 1
    have he : ∀ m, (columnSign a.val m : ℝ) = ∏ i, f i (m i) := by
      intro m
      simp [columnSign, f, apply_ite Int.cast]
    simp_rw [he]
    rw [← Fintype.prod_sum f]
    obtain ⟨i, hi⟩ := a.property
    exact prod_eq_zero (mem_univ i) (by simp [f, hi, sign])
  have ha (m : ColumnWord t) : (if columnSign a.val m = 1 then (1 : ℝ) else 0) =
      ((columnSign a.val m : ℝ) + 1) / 2 := by
    rcases columnSign_cases a.val m with h | h <;> norm_num [h]
  simp_rw [ha, div_eq_mul_inv]
  rw [← sum_mul, sum_add_distrib, hz]
  simp [ColumnWord]

/-- Unmarked positions impose no test. -/
def columnPass (S : ColumnMarks G L) (w : S → ColumnLabel t)
    (g : Fin G) (c : ColumnChoice L t) : Prop :=
  if p : (g, c.1) ∈ S then columnSign (w ⟨(g, c.1), p⟩).val c.2 = 1 else True

instance (S : ColumnMarks G L) (w : S → ColumnLabel t) (g : Fin G) (c : ColumnChoice L t) :
    Decidable (columnPass S w g c) := by unfold columnPass; split <;> infer_instance

def columnMiss (S : ColumnMarks G L) (w : S → ColumnLabel t) : Finset (ColumnRow G L t) :=
  Fintype.piFinset fun g => univ.filter (columnPass S w g)

theorem mem_columnMiss (S : ColumnMarks G L) (w : S → ColumnLabel t) (r : ColumnRow G L t) :
    r ∈ columnMiss S w ↔ ∀ g, columnPass S w g (r g) := by
  simp [columnMiss, Fintype.mem_piFinset]

private theorem column_group_count (S : ColumnMarks G L) (w : S → ColumnLabel t) (g : Fin G)
    (hL : 0 < L) :
    ((univ.filter (columnPass S w g)).card : ℝ) ≤
      Fintype.card (ColumnChoice L t) * Real.exp
        (-(∑ l : Fin L, if (g,l) ∈ S then (1 : ℝ) else 0) / (2 * L)) := by
  have he (l : Fin L) :
      (∑ m : ColumnWord t, if columnPass S w g (l,m) then (1 : ℝ) else 0) =
        2 ^ t - (if (g,l) ∈ S then (1 : ℝ) else 0) * (2 ^ t / 2) := by
    by_cases p : (g,l) ∈ S
    · simp only [columnPass, dite_eq_left p, ite_eq_left p]
      refine (columnSign_fair (w ⟨(g,l), p⟩)).trans ?_
      ring
    · simp [columnPass, p, ColumnWord]
  rw [← sum_boole, Fintype.sum_prod_type]
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [ColumnChoice, ColumnWord, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have hl : (L : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Independent sampling across groups, with no regularity requirement on the marks. -/
theorem columnMiss_card (S : ColumnMarks G L) (w : S → ColumnLabel t) (hL : 0 < L) :
    ((columnMiss S w).card : ℝ) ≤ Fintype.card (ColumnRow G L t) *
      Real.exp (-(S.card : ℝ) / (2 * L)) := by
  rw [columnMiss, Fintype.card_piFinset, Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun g _ => column_group_count S w g hL)).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [prod_mul_distrib, prod_const, card_univ, ← Real.exp_sum, ← sum_mul, sum_neg_distrib,
    ← Fintype.sum_prod_type (fun p : Fin G × Fin L => if p ∈ S then (1 : ℝ) else 0), sum_boole]
  simp [ColumnRow]

#check columnMiss_card
#print axioms columnMiss_card
end AdaptiveMCSP
