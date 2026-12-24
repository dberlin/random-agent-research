module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace PartialComposition.Weighted
open Finset

variable {l : ℕ}

/-- Each coordinate occurs in the same number of sets on a fixed layer. -/
private theorem layer_weight_sum (B : Finset (Fin l)) (m : ℕ) (v : Fin l → ℝ) :
    (∑ S ∈ B.powersetCard (m+1), ∑ i ∈ S, v i) =
      ((B.card - 1).choose m : ℝ) * ∑ i ∈ B, v i := by
  calc
    _ = ∑ S ∈ B.powersetCard (m+1), ∑ i ∈ B, if {i} ⊆ S then v i else 0 := by
      refine sum_congr rfl fun S hS => ?_
      have h : B.filter (fun i => {i} ⊆ S) = S := by
        ext i
        simp only [mem_filter, singleton_subset_iff, and_iff_right_of_imp
          (show i ∈ S → i ∈ B from fun hi => (mem_powersetCard.mp hS).1 hi)]
      rw [← sum_filter, h]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        card_filter_powersetCard_subset {i} B (m+1) (singleton_subset_iff.mpr hi) (by simp)]
      simp

/-- If a nonnegative target `w` is at most twice the average, the mean
square is at least `w²/4`. This form does not divide by the layer size. -/
private theorem layer_square_bound {α : Type} (T : Finset α) (y : α → ℝ) {w : ℝ}
    (hw : 0 ≤ w) (h : T.card * w ≤ 2 * ∑ S ∈ T, y S) :
    w ^ 2 / 4 * T.card ≤ ∑ S ∈ T, y S ^ 2 := by
  have hsq : ∑ S ∈ T, (w * y S - w ^ 2 / 4) ≤ ∑ S ∈ T, y S ^ 2 := by
    exact sum_le_sum fun S _ => by nlinarith [sq_nonneg (y S - w / 2)]
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsq
  nlinarith [mul_le_mul_of_nonneg_left h hw]

/-- A witness for the head term of the weighted adjacent-layer bound.
Keep the first `2*p-1` bits free and set the rest to zero. The two central
layers then have equal size, and each free bit occurs in at least half of
the upper layer. No ordering or strict positivity of the weights is needed. -/
theorem head_witness {p : ℕ} (hp : 1 ≤ p) (hl : 2*p-1 ≤ l)
    (v : Fin l → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∃ f : Finset (Fin l) → ℝ,
      0 < (∑ A ∈ univ.powersetCard (p-1), f A ^ 2) ∧
      (∑ i : Fin l with i.val < p, v i) ^ 2 / 4 ≤
        (∑ S ∈ univ.powersetCard p, (∑ i ∈ S, v i * f (S.erase i)) ^ 2) /
          (∑ A ∈ univ.powersetCard (p-1), f A ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  change 2*(m+1)-1 ≤ l at hl
  let B := univ.filter (fun i : Fin l => i.val < 2*m+1)
  have hB : B.card = 2*m+1 := Fin.card_filter_val_lt.trans (min_eq_right (by omega))
  let f := fun A : Finset (Fin l) => if A ⊆ B then (1 : ℝ) else 0
  let T := B.powersetCard (m+1)
  have hT : T.card = (2*m+1).choose m := by
    rw [show T = B.powersetCard (m+1) from rfl, card_powersetCard, hB, Nat.choose_symm_half]
  have hnorm : (∑ A ∈ univ.powersetCard m, f A ^ 2) = (T.card : ℝ) := by
    rw [← sum_subset (powersetCard_mono (n := m) (subset_univ B)) (by
      intro A hA hnot
      have ha : ¬ A ⊆ B := fun h => hnot (mem_powersetCard.mpr ⟨h, (mem_powersetCard.mp hA).2⟩)
      simp [f, ha])]
    calc
      _ = ∑ _A ∈ B.powersetCard m, (1 : ℝ) := by
        exact sum_congr rfl fun A hA => by simp [f, (mem_powersetCard.mp hA).1]
      _ = _ := by simp [card_powersetCard, hB, hT]
  have hpos : 0 < ∑ A ∈ univ.powersetCard m, f A ^ 2 := by
    rw [hnorm, hT]
    exact_mod_cast Nat.choose_pos (by omega : m ≤ 2*m+1)
  refine ⟨f, hpos, (le_div_iff₀ hpos).mpr ?_⟩
  let H := univ.filter (fun i : Fin l => i.val < m+1)
  have hHB : H ⊆ B := by
    intro i hi
    have := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hw : 0 ≤ ∑ i ∈ H, v i := sum_nonneg fun i _ => hv i
  have hcount : (T.card : ℝ) ≤ 2 * ((2*m).choose m : ℝ) := by
    have he := Nat.add_one_mul_choose_eq (2*m) m
    rw [Nat.choose_symm_half] at he
    rw [hT]
    suffices (2*m+1).choose m ≤ 2 * (2*m).choose m by exact_mod_cast this
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    rw [← he]
    nlinarith
  have havg : T.card * (∑ i ∈ H, v i) ≤ 2 * ∑ S ∈ T, ∑ i ∈ S, v i := by
    unfold T
    rw [layer_weight_sum, hB, Nat.add_sub_cancel, ← mul_assoc]
    exact mul_le_mul hcount (sum_le_sum_of_subset_of_nonneg hHB (fun i _ _ => hv i)) hw
      (by positivity)
  rw [hnorm]
  refine (layer_square_bound T (fun S => ∑ i ∈ S, v i) hw havg).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (powersetCard_mono (subset_univ B))
    (fun S _ _ => sq_nonneg _))
  apply le_of_eq
  refine sum_congr rfl fun S hS => ?_
  congr 1
  refine sum_congr rfl fun i _ => ?_
  have h : S.erase i ⊆ B := (erase_subset i S).trans (mem_powersetCard.mp hS).1
  simp [f, h]

#check head_witness
#print axioms head_witness

end PartialComposition.Weighted
