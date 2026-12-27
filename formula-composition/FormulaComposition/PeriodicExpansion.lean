module

public import FormulaComposition.RootPhase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Periodic

open Finset ZMod AddChar

variable {m k : ℕ} [NeZero m] {X : Type}

def weight (R : Tables k X) (x : Fin k → X) : ZMod m :=
  ∑ i, if R i (x i) then 1 else 0

/-- The support of the periodic outer predicate, viewed as a subset of the
residue classes. MOD is the singleton `{0}`. -/
def value (A : Finset (ZMod m)) (R : Tables k X) (x : Fin k → X) := decide (weight R x ∈ A)

noncomputable def density (A : Finset (ZMod m)) := (A.card : ℝ) / m

noncomputable def centered (A : Finset (ZMod m)) (R : Tables k X) (x : Fin k → X) : ℝ :=
  boolInd (value A R x) - density A

noncomputable def coeff (A : Finset (ZMod m)) (j : ZMod m) : ℂ :=
  (∑ a ∈ A, stdAddChar (-(a * j))) / A.card

theorem coeff_norm (A : Finset (ZMod m)) (j : ZMod m) : ‖coeff A j‖ ≤ 1 := by
  by_cases h : A.Nonempty
  · rw [coeff, norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))]
    refine (norm_sum_le _ _).trans ?_
    simp
  · simp [not_nonempty_iff_eq_empty.mp h, coeff]

theorem density_bounds (A : Finset (ZMod m)) : 0 ≤ density A ∧ density A ≤ 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨by unfold density; positivity, ?_⟩
  rw [density, div_le_iff₀ hm, one_mul]
  exact Nat.cast_le.mpr (by simpa using card_le_univ A)

theorem centered_bound (A : Finset (ZMod m)) (R : Tables k X) (x : Fin k → X) :
    |centered A R x| ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := density_bounds A
  unfold centered
  cases value A R x <;> norm_num [boolInd, abs_le] <;> constructor <;> linarith

theorem wave_char (R : Tables k X) (x : Fin k → X) (j : ZMod m) :
    wave (stdAddChar j) R x = stdAddChar (weight R x * j) := by
  have hs (I : Finset (Fin k)) (f : Fin k → ZMod m) :
      stdAddChar (∑ i ∈ I, f i) = ∏ i ∈ I, stdAddChar (f i) := by
    induction I using Finset.cons_induction with
    | empty => simp
    | cons i I hi ih => rw [sum_cons, prod_cons, map_add_eq_mul, ih]
  rw [weight, sum_mul, hs, wave]
  apply prod_congr rfl
  intro i _
  cases R i (x i) <;> simp [letter]

private theorem orthogonal (b : ZMod m) :
    ∑ j : ZMod m, stdAddChar (b * j) = if b = 0 then (m : ℂ) else 0 := by
  split
  · next h => simp [h]
  · next h => exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar m h)

private theorem expansion (A : Finset (ZMod m)) (hA : A.Nonempty) (b : ZMod m) :
    (A.card : ℂ) * ∑ j ∈ univ.erase (0 : ZMod m), coeff A j * stdAddChar (b * j) =
      ((if b ∈ A then (m : ℂ) else 0) - A.card) := by
  have hp : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr hA).ne'
  have h (j : ZMod m) : (A.card : ℂ) * (coeff A j * stdAddChar (b * j)) =
      ∑ a ∈ A, stdAddChar ((b - a) * j) := by
    rw [← mul_assoc, coeff, mul_div_cancel₀ _ hp, sum_mul]
    apply sum_congr rfl
    intro a _
    rw [← map_add_eq_mul, sub_mul, sub_eq_add_neg, add_comm]
  rw [mul_sum]
  simp_rw [h]
  have hfull : ∑ j : ZMod m, ∑ a ∈ A, stdAddChar ((b - a) * j) =
      if b ∈ A then (m : ℂ) else 0 := by
    rw [sum_comm]; simp [orthogonal, sub_eq_zero]
  rw [← hfull, ← add_sum_erase univ (fun j => ∑ a ∈ A, stdAddChar ((b - a) * j)) (mem_univ 0)]
  simp

/-- Fourier inversion keeping the coefficient mass at most one for MOD,
and at most m for general predicates. -/
theorem centered_expansion (A : Finset (ZMod m)) (hA : A.Nonempty)
    (R : Tables k X) (x : Fin k → X) :
    centered A R x = density A * ∑ j ∈ univ.erase (0 : ZMod m),
      (coeff A j * wave (stdAddChar j) R x).re := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos _)
  have hh := congrArg Complex.re (expansion A hA (weight R x))
  rw [← Complex.ofReal_natCast A.card, Complex.re_ofReal_mul, Complex.re_sum, Complex.sub_re,
    Complex.ofReal_re] at hh
  simp_rw [wave_char]
  unfold centered value density boolInd
  apply mul_left_cancel₀ hm.ne'
  rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hm.ne', hh]
  by_cases h : weight R x ∈ A <;> simp [h]

/-- It suffices to test one signed projection at each nonzero frequency. -/
theorem centered_test [Fintype X] (A : Finset (ZMod m)) (hA : A.Nonempty)
    (R : Tables k X) (g : (Fin k → X) → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j : ZMod m, j ≠ 0 →
      |overlap g (fun x => (coeff A j * wave (stdAddChar j) R x).re)| ≤ t) :
    |overlap g (centered A R)| ≤ A.card * t := by
  let I := univ.erase (0 : ZMod m)
  let f (j : ZMod m) (x : Fin k → X) := (coeff A j * wave (stdAddChar j) R x).re
  have he : overlap g (centered A R) = density A * overlap g (fun x => ∑ j ∈ I, f j x) := by
    unfold overlap
    rw [← expUnif_mul]; congr 1; funext x
    rw [centered_expansion A hA, mul_left_comm]
  rw [he, abs_mul, abs_of_nonneg (density_bounds A).1, overlap_sum_right I g f]
  have hi : I.card ≤ m := by simpa using card_le_univ I
  have hs : (∑ j ∈ I, |overlap g (f j)|) ≤ (m : ℝ) * t := by
    refine (sum_le_sum (fun j hj => h j (mem_erase.mp hj).1)).trans ?_
    rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) ht
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hs) (density_bounds A).1).trans ?_
  rw [← mul_assoc, density, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne m))]

end FormulaComposition.Periodic
