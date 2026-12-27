module

public import FormulaComposition.SelectorConnectivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Selector

open FormulaComposition.Count Finset Function Blocks Filter Real
open scoped Classical
noncomputable section

variable {k u : ℕ} {ε : ℝ}

def allOnes (z : Bits k) := decide (∀ i, z i = true)

theorem allOnes_essential (k : ℕ) : Essential (allOnes (k := k)) := by
  intro i
  refine ⟨fun _ => true,?_⟩
  have hh : ¬∀ j, update (fun _ : Fin k => true) i false j = true := fun h => by
    simpa using h i
  simp [allOnes,hh]

def ZeroRow (R : Tables k (Bits u)) := ∃ i, R i = fun _ => false

private theorem zero_table (u : ℕ) :
    prob (fun r : Bits u → Bool => r = fun _ => false) = 1 / (2 : ℝ)^(2^u : ℕ) := by
  have heq : (univ.filter fun r : Bits u → Bool => r = fun _ => false) = {fun _ => false} := by
    ext r; simp
  rw [prob_card,heq]; simp [Bits]

theorem zero_rows (k u : ℕ) : prob (ZeroRow (k := k) (u := u)) =
    1 - (1 - 1 / (2 : ℝ)^(2^u : ℕ))^k := by
  let f (r : Bits u → Bool) := if r = (fun _ => false) then (0 : ℝ) else 1
  have hs : expUnif f + prob (fun r : Bits u → Bool => r = fun _ => false) = 1 := by
    rw [← mean_bit,← expUnif_add,← expUnif_const (X := Bits u → Bool) 1]
    apply congrArg expUnif; funext r; unfold f bit; split <;> norm_num
  rw [zero_table] at hs
  have ht : expUnif f = 1 - 1 / (2 : ℝ)^(2^u : ℕ) := by linarith
  rw [← ht,← expUnif_iid k f,eq_sub_iff_add_eq,← mean_bit,← expUnif_add,
    ← expUnif_const (X := Tables k (Bits u)) 1]
  apply congrArg expUnif; funext R
  by_cases h : ZeroRow R
  · obtain ⟨i,hi⟩ := h
    have hp : ∏ j, f (R j) = 0 := prod_eq_zero (mem_univ i) (by simp [f,hi])
    rw [hp]; simp [bit,show ZeroRow R from ⟨i,hi⟩]
  · have hn (i) : R i ≠ (fun _ => false) := fun hh => h ⟨i,hh⟩
    simp [bit,h,f,hn]

theorem zero_row_easy (hu : 2 ≤ u) (he : ε ≤ (k : ℝ)) (R : Tables k (Bits u))
    (h : ZeroRow R) : Computes R allOnes (size (cutRate (allOnes (k := k)) - ε) u) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨.const false,?_,fun x => ?_⟩
  · have hk : (k : ℝ) ≤ cutRate (allOnes (k := k)) :=
      le_min (by linarith [Nat.cast_nonneg (α := ℝ) k]) (le_add_of_nonneg_right (by positivity))
    have hp : 0 < log (u : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < u))
    rw [RawFormula.leaves,Nat.cast_zero]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (he.trans hk)) (by positivity))
      (div_nonneg hp.le (log_pos (by norm_num)).le)
  · have hn : ¬∀ j, R j (x j) = true := fun hh => by simpa [hi] using hh i
    simp [RawFormula.eval,allOnes,hn]

/-- A single specified row already costs `2^(-N)`, independently of the
slack, even though every coordinate of AND is essential. -/
theorem theorem6_and_row (hu : 2 ≤ u) (hk : 1 ≤ k) (he : ε ≤ (k : ℝ)) :
    1 / (2 : ℝ)^(2^u : ℕ) ≤ prob (fun R : Tables k (Bits u) =>
      Computes R allOnes (size (cutRate (allOnes (k := k)) - ε) u)) := by
  let i : Fin k := ⟨0,hk⟩
  rw [← zero_table,← Smooth.prob_coord i (fun r : Bits u → Bool => r = fun _ => false)]
  exact prob_mono fun R hr => zero_row_easy hu he R ⟨i,hr⟩

/-- At `k = 2^N` the failure probability stays bounded away from zero. -/
theorem theorem6_and_growing (hu : 2 ≤ u) (hk : k = 2^(2^u : ℕ)) (he : ε ≤ (k : ℝ)) :
    1 - exp (-1) ≤ prob (fun R : Tables k (Bits u) =>
      Computes R allOnes (size (cutRate (allOnes (k := k)) - ε) u)) := by
  refine le_trans ?_ (prob_mono (zero_row_easy hu he))
  rw [zero_rows,sub_le_sub_iff_left]
  have hp : 0 < (k : ℝ) := by rw [hk]; positivity
  have h1 : 1 ≤ (k : ℝ) := by rw [hk]; exact_mod_cast Nat.one_le_pow _ _ (by decide : 0 < 2)
  rw [← show (k : ℝ) = 2^(2^u : ℕ) by rw [hk]; simp]
  have hm : 1 - 1 / (k : ℝ) ≤ exp (-(1 / k)) := by linarith [add_one_le_exp (-(1/(k:ℝ)))]
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (div_le_self zero_le_one h1)) hm k).trans ?_
  rw [← exp_nat_mul,mul_neg,← mul_div_assoc,mul_one,div_self hp.ne']

end
end FormulaComposition.Selector

#check FormulaComposition.Selector.allOnes_essential
#print axioms FormulaComposition.Selector.allOnes_essential
#check FormulaComposition.Selector.zero_rows
#print axioms FormulaComposition.Selector.zero_rows
#check FormulaComposition.Selector.theorem6_and_row
#print axioms FormulaComposition.Selector.theorem6_and_row
#check FormulaComposition.Selector.theorem6_and_growing
#print axioms FormulaComposition.Selector.theorem6_and_growing
