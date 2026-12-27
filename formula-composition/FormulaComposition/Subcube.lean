module

public import FormulaComposition.ConjunctionAndCorrelation
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Finset

variable {q : ℕ}

/-- Uniform sampling on the subcube with coordinates `A` fixed to `c`.
The dummy coordinates in the random seed are ignored. -/
def pin (A : Finset (Fin q)) (c y : Fin q → Bool) : Fin q → Bool :=
  fun i => if i ∈ A then c i else y i

noncomputable def cubeMean (A : Finset (Fin q)) (c : Fin q → Bool)
    (f : (Fin q → Bool) → ℝ) : ℝ := expUnif fun y => f (pin A c y)

def cubeChar (T : Finset (Fin q)) (x : Fin q → Bool) := ∏ j ∈ T, boolSign (x j)

private def toggle (i : Fin q) (x : Fin q → Bool) : Fin q → Bool :=
  fun j => if j = i then !(x j) else x j

private theorem toggle_involutive (i : Fin q) : Function.Involutive (toggle i) := by
  intro x; funext j; by_cases h : j = i <;> simp [toggle, h]

private theorem toggle_sum (i : Fin q) (f : (Fin q → Bool) → ℝ) :
    ∑ x, f (toggle i x) = ∑ x, f x := by
  let e : Equiv.Perm (Fin q → Bool) :=
    ⟨toggle i, toggle i, toggle_involutive i, toggle_involutive i⟩
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Conditioning on one more bit adds a single Walsh twist. -/
theorem cubeMean_insert {A : Finset (Fin q)} {i : Fin q} (hi : i ∉ A)
    (c : Fin q → Bool) (f : (Fin q → Bool) → ℝ) :
    cubeMean (insert i A) c f = cubeMean A c f + boolSign (c i) *
      cubeMean A c (fun x => f x * boolSign (x i)) := by
  let F (x : Fin q → Bool) := f (pin (insert i A) c x)
  let G (x : Fin q → Bool) := f (pin A c x) + boolSign (c i) * (f (pin A c x) * boolSign (x i))
  have hfix (x : Fin q → Bool) : F (toggle i x) = F x := by
    unfold F
    congr 1; funext j; by_cases h : j = i <;> simp [toggle, pin, h]
  have hmatch (x : Fin q → Bool) (h : x i = c i) : G x = 2 * F x := by
    have he : pin A c x = pin (insert i A) c x := by
      funext j; by_cases e : j = i <;> simp [pin, e, hi, h]
    unfold G F
    rw [he, h]
    cases c i <;> norm_num [boolSign] <;> ring
  have hmiss (x : Fin q → Bool) (h : x i ≠ c i) : G x = 0 := by
    unfold G
    cases a : x i <;> cases b : c i <;> simp [a, b] at h <;> norm_num [boolSign]
  have hp (x : Fin q → Bool) : G x + G (toggle i x) = 2 * F x := by
    by_cases h : x i = c i
    · rw [hmatch x h, hmiss (toggle i x) (by simp [toggle, h]), add_zero]
    · have he : toggle i x i = c i := by
        simp only [toggle, ite_true]
        cases a : x i <;> cases b : c i <;> simp_all
      rw [hmiss x h, hmatch _ he, hfix, zero_add]
  have hs : ∑ x, G x = ∑ x, F x := by
    have h := sum_congr (s₁ := univ) rfl fun x _ => hp x
    rw [sum_add_distrib, toggle_sum i G, ← mul_sum] at h
    linarith
  unfold cubeMean expUnif
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  change (∑ x, F x) / _ = _
  rw [← hs]
  have he (x : Fin q → Bool) : pin A c x i = x i := by simp [pin, hi]
  simp only [G, he]

/-- A codimension-r subcube costs at most a factor 2^r. Only twists on
subsets of the fixed coordinates need to be controlled. -/
theorem subcube_bias (A : Finset (Fin q)) (c : Fin q → Bool)
    (f : (Fin q → Bool) → ℝ) (δ : ℝ)
    (ht : ∀ T ⊆ A, |expUnif (fun x => f x * cubeChar T x)| ≤ δ) :
    |cubeMean A c f| ≤ (2 : ℝ) ^ A.card * δ := by
  induction A using Finset.induction_on generalizing f with
  | empty =>
    have he (x : Fin q → Bool) : pin ∅ c x = x := by funext i; simp [pin]
    simpa [cubeMean, he, cubeChar] using ht ∅ (empty_subset _)
  | @insert i A hi ih =>
    have h₁ := ih f (fun T hT => ht T (hT.trans (subset_insert _ _)))
    have h₂ : |cubeMean A c (fun x => f x * boolSign (x i))| ≤ (2 : ℝ) ^ A.card * δ := by
      apply ih
      intro T hT
      have h := ht (insert i T) (insert_subset_insert i hT)
      simpa only [cubeChar, prod_insert (show i ∉ T from fun h => hi (hT h)), mul_assoc] using h
    rw [cubeMean_insert hi, card_insert_of_notMem hi, pow_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_boolSign, one_mul]
    linarith

end FormulaComposition
