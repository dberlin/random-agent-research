module

public import Mathlib

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

/-- One independent fair sign per address when the Boolean table is uniform. -/
def tableSign (b : Bool) : ℝ := if b then -1 else 1

def tableMean (f : (A → Bool) → ℝ) : ℝ :=
  (∑ g, f g) / (2 : ℝ) ^ Fintype.card A

/-- The character sum vanishes exactly when some address occurs oddly. -/
theorem tableSign_sum (x : I → A) :
    (∑ g : A → Bool, ∏ i, tableSign (g (x i))) =
      if ∀ a, (∑ i, if x i = a then 1 else 0 : ℕ) % 2 = 0
      then (2 : ℝ) ^ Fintype.card A else 0 := by
  let n (a : A) : ℕ := ∑ i, if x i = a then 1 else 0
  have hbit (m : ℕ) : (∑ b, tableSign b ^ m) = if m % 2 = 0 then 2 else 0 := by
    rw [Fintype.sum_bool]
    change (-1 : ℝ) ^ m + 1 ^ m = _
    split
    next h => rw [(Nat.even_iff.mpr h).neg_one_pow, one_pow, one_add_one_eq_two]
    next h => rw [(Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp h)).neg_one_pow,
      one_pow, neg_add_cancel]
  calc
    _ = ∑ g : A → Bool, ∏ a, tableSign (g a) ^ n a := by
      refine sum_congr rfl fun g _ => ?_
      simp only [n, ← prod_pow_eq_pow_sum, pow_ite, pow_one, pow_zero]
      rw [prod_comm]
      exact prod_congr rfl fun i _ => (Fintype.prod_ite_eq (x i) (fun a => tableSign (g a))).symm
    _ = ∏ a, ∑ b, tableSign b ^ n a := (Fintype.prod_sum (fun a b => tableSign b ^ n a)).symm
    _ = _ := by simp only [hbit, prod_ite_zero, mem_univ, forall_const, prod_const, card_univ, n]

/-- Expand the power first, then sum the shared table out of each monomial. -/
private theorem expandTableMoment (w : (I → A) → ℝ) (q : ℕ) :
    (∑ g : A → Bool, (∑ x, w x * ∏ i, tableSign (g (x i))) ^ q) =
      ∑ X : Fin q → I → A, (∏ j, w (X j)) *
        ∑ g : A → Bool, ∏ z : Fin q × I, tableSign (g (X z.1 z.2)) := by
  have expand (g : A → Bool) : (∑ x, w x * ∏ i, tableSign (g (x i))) ^ q =
      ∑ X : Fin q → I → A, (∏ j, w (X j)) * ∏ j, ∏ i, tableSign (g (X j i)) := by
    simpa only [prod_const, card_univ, Fintype.card_fin, prod_mul_distrib] using
      Fintype.prod_sum (fun (_ : Fin q) (x : I → A) => w x * ∏ i, tableSign (g (x i)))
  simp only [expand, Fintype.prod_prod_type, mul_sum]
  rw [sum_comm]

/-- Coefficientwise absolute domination suffices for every raw integral moment.
The coefficient arrays need not factor. Repeated addresses are allowed. -/
theorem tableMoment_mono (w v : (I → A) → ℝ) (h : ∀ x, |w x| ≤ v x) (q : ℕ) :
    tableMean (fun g => (∑ x, w x * ∏ i, tableSign (g (x i))) ^ q) ≤
      tableMean (fun g => (∑ x, v x * ∏ i, tableSign (g (x i))) ^ q) := by
  unfold tableMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [expandTableMoment, expandTableMoment]
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_right ?_ ?_
  · refine (le_abs_self _).trans ?_
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => h (X j))
  · rw [tableSign_sum (fun z : Fin q × I => X z.1 z.2)]
    split <;> positivity

/-- A fixed path's signed tensor, including its indicator, against the row laws. -/
def pathValue (p : I → A → ℝ) (t : (I → A) → ℝ) (g : A → Bool) : ℝ :=
  ∑ x : I → A, ((∏ i, p i (x i)) * t x) * ∏ i, tableSign (g (x i))

def rowForm (p : A → ℝ) (g : A → Bool) : ℝ := ∑ a, p a * tableSign (g a)

/-- The unsigned tensor factors pointwise, before averaging over the table. -/
theorem pathValue_one (p : I → A → ℝ) (g : A → Bool) :
    pathValue p (fun _ => 1) g = ∏ i, rowForm (p i) g := by
  simpa only [pathValue, rowForm, mul_one, prod_mul_distrib] using
    (Fintype.prod_sum (fun i a => p i a * tableSign (g a))).symm

/-- Nonnegative row weights need not be normalized or identical. -/
theorem pathMoment_le_one (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (t : (I → A) → ℝ) (ht : ∀ x, |t x| ≤ 1) (q : ℕ) :
    tableMean (fun g => pathValue p t g ^ q) ≤
      tableMean (fun g => pathValue p (fun _ => 1) g ^ q) := by
  unfold pathValue
  apply tableMoment_mono
  intro x
  have hn : 0 ≤ ∏ i, p i (x i) := prod_nonneg fun i _ => hp i _
  rw [abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (ht x) hn

/-- Even absolute moments of a bounded path are dominated by the product
of the row forms' powers, all evaluated on the same uniform table. -/
theorem pathEvenMoment_le (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (t : (I → A) → ℝ) (ht : ∀ x, |t x| ≤ 1) {q : ℕ} (hq : Even q) :
    tableMean (fun g => |pathValue p t g| ^ q) ≤
      tableMean (fun g => ∏ i, |rowForm (p i) g| ^ q) := by
  simp only [hq.pow_abs, prod_pow]
  simpa only [pathValue_one] using pathMoment_le_one p hp t ht q

/-- Partitioning the coefficient support into fibers costs nothing in the
sum of positive even moments, even when different draws repeat addresses. -/
theorem fiberEvenMoment_le {V : Type*} [Fintype V] (p : I → A → ℝ)
    (hp : ∀ i a, 0 ≤ p i a) (t : (I → A) → ℝ) (ht : ∀ x, |t x| ≤ 1)
    (tag : (I → A) → V) {q : ℕ} (hq : 0 < q) (he : Even q) :
    (∑ v, tableMean (fun g => |pathValue p (fun x => if tag x = v then t x else 0) g| ^ q)) ≤
      tableMean (fun g => ∏ i, |rowForm (p i) g| ^ q) := by
  simp only [he.pow_abs, prod_pow, ← pathValue_one]
  unfold tableMean pathValue
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [expandTableMoment]
  rw [sum_comm]
  refine sum_le_sum fun X _ => ?_
  let j₀ : Fin q := ⟨0, hq⟩
  rw [sum_eq_single_of_mem (tag (X j₀)) (mem_univ _)]
  · refine mul_le_mul_of_nonneg_right ?_ ?_
    · refine (le_abs_self _).trans ?_
      rw [abs_prod]
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
      have h : 0 ≤ ∏ i, p i (X j i) := prod_nonneg fun i _ => hp i _
      rw [abs_mul, abs_of_nonneg h]
      apply mul_le_mul_of_nonneg_left _ h
      split
      · exact ht _
      · simp
    · rw [tableSign_sum (fun z : Fin q × I => X z.1 z.2)]
      split <;> positivity
  · intro v _ hv
    rw [prod_eq_zero (mem_univ j₀) (by simp [Ne.symm hv]), zero_mul]

end

end SelectiveLookup
