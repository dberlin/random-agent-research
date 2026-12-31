module

public import DenseHCCounts

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

abbrev Flow (V : Type) := V → V → ℝ

namespace Flow

variable {V I : Type} [Fintype V]

noncomputable def total (W : Flow V) (P : V → V → Prop) :=
  ∑ i, ∑ j, if P i j then W i j else 0

noncomputable def rect (W : Flow V) (X Y : V → Prop) := total W fun i j => X i ∧ Y j

structure Uniform (W : Flow V) (C : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ W i j
  cap : ∀ i j, W i j * Nat.card V ≤ C
  row : ∀ i, ∑ j, W i j = 1
  col : ∀ j, ∑ i, W i j = 1

theorem total_none (W : Flow V) : total W (fun _ _ => False) = 0 := by simp [total]

theorem total_congr (W : Flow V) {P Q : V → V → Prop} (h : ∀ i j, P i j ↔ Q i j) :
    total W P = total W Q := by
  rw [show P = Q from funext fun i => funext fun j => propext (h i j)]

theorem total_nonneg {W : Flow V} (nn : ∀ i j, 0 ≤ W i j) (P : V → V → Prop) :
    0 ≤ total W P := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => by split <;> first | exact nn i j | exact le_rfl

theorem total_mono {W : Flow V} (nn : ∀ i j, 0 ≤ W i j) {P Q : V → V → Prop}
    (h : ∀ i j, P i j → Q i j) : total W P ≤ total W Q := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  by_cases hp : P i j
  · simp [hp,h i j hp]
  · rw [ite_eq_right hp]; split <;> first | exact nn i j | exact le_rfl

theorem total_union {W : Flow V} (nn : ∀ i j, 0 ≤ W i j) {P Q T : V → V → Prop}
    (h : ∀ i j, P i j → Q i j ∨ T i j) : total W P ≤ total W Q + total W T := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hp : P i j
  · rcases h i j hp with hq|ht
    · rw [ite_eq_left hp,ite_eq_left hq]; exact le_add_of_nonneg_right (by split <;> simp [nn])
    · rw [ite_eq_left hp,ite_eq_left ht]; exact le_add_of_nonneg_left (by split <;> simp [nn])
  · rw [ite_eq_right hp]
    exact add_nonneg (by split <;> simp [nn]) (by split <;> simp [nn])

theorem total_split (W : Flow V) (P Q : V → V → Prop) :
    total W (fun i j => P i j ∧ Q i j) + total W (fun i j => P i j ∧ ¬ Q i j) = total W P := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : Q i j <;> simp [h]

variable {W : Flow V} {C : ℝ}

theorem Uniform.rows (h : Uniform W C) (X : V → Prop) :
    total W (fun i _ => X i) = size X := by
  rw [size_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : X i <;> simp [ind, hi, h.row]

theorem Uniform.cols (h : Uniform W C) (Y : V → Prop) :
    total W (fun _ j => Y j) = size Y := by
  rw [size_sum, total, sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hj : Y j <;> simp [ind, hj, h.col]

theorem Uniform.cut (h : Uniform W C) (X Y : V → Prop) :
    size X - size Y = rect W X (fun j => ¬ Y j) - rect W (fun i => ¬ X i) Y := by
  have r := total_split W (fun i _ => X i) (fun _ j => Y j)
  have c := total_split W (fun _ j => Y j) (fun i _ => X i)
  rw [h.rows] at r
  rw [h.cols] at c
  have c' : rect W X Y + rect W (fun i => ¬ X i) Y = size Y := by
    exact (congrArg₂ (· + ·) (total_congr W fun _ _ => and_comm)
      (total_congr W fun _ _ => and_comm)).trans c
  change rect W X Y + rect W X (fun j => ¬ Y j) = size X at r
  linarith

theorem Uniform.row_cap (h : Uniform W C) (P : V → V → Prop) (i : V) :
    (∑ j, if P i j then W i j else 0) * Nat.card V ≤ C * size (P i) := by
  rw [sum_mul,size_sum,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : P i j
  · simpa only [ind,ite_eq_left hj,mul_one] using h.cap i j
  · simp [hj,ind]

theorem Uniform.loss (h : Uniform W C) {P : V → V → Prop} {B : ℝ}
    (bound : ∀ i, size (P i) ≤ B) (hc : 0 ≤ C) (ne : 0 < Nat.card V) : total W P ≤ C * B := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Nat.card V by exact_mod_cast ne)
  rw [total,sum_mul]
  calc
    _ ≤ ∑ _i : V, C * B := sum_le_sum fun i _ =>
      (h.row_cap P i).trans (mul_le_mul_of_nonneg_left (bound i) hc)
    _ = _ := by simp [Nat.card_eq_fintype_card,mul_comm]

/-- A supported position is guaranteed even after excluding prescribed
physical vertices at either end. -/
theorem Uniform.fresh (h : Uniform W C) (P : V → V → Prop) (B : V → Prop)
    (large : 2 * size B < total W P) : ∃ i j, P i j ∧ 0 < W i j ∧ ¬ B i ∧ ¬ B j := by
  by_contra! hn
  let good := fun i j => P i j ∧ 0 < W i j
  have he : total W P = total W good := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases (h.nonneg i j).eq_or_lt with he|hp
    · simp [good,← he]
    · simp [good,hp]
  have hu : total W good ≤ total W (fun i _ => B i) + total W (fun _ j => B j) := by
    apply total_union h.nonneg
    intro i j hij
    exact or_iff_not_imp_left.mpr (hn i j hij.1 hij.2)
  rw [h.rows,h.cols] at hu
  linarith

end Flow
end DenseHC.Factor
