module

public import DenseHCFixedDegree

@[expose] public section

namespace DenseHC.Factor.Approx
open Finset
open scoped Classical

variable {V : Type} [Fintype V]

noncomputable def row (A : DGraph V) (d : ℕ) (i : V) : ℝ := size (A i) - d
noncomputable def col (A : DGraph V) (d : ℕ) (j : V) : ℝ := size (fun i => A i j) - d
noncomputable def energy (A : DGraph V) (d : ℕ) :=
  (∑ i, row A d i ^ 2) + ∑ j, col A d j ^ 2
noncomputable def sign (P : Prop) : ℝ := if P then -1 else 1
noncomputable def gain (A : DGraph V) (d : ℕ) (i j : V) :=
  -(sign (A i j)) * (row A d i + col A d j)
noncomputable def entries (P : DGraph V) : ℝ := ∑ i, size (P i)
noncomputable def distance (A R : DGraph V) := entries fun i j => ¬ (A i j ↔ R i j)

def toggle (A P : DGraph V) : DGraph V := fun i j => ¬ (A i j ↔ P i j)

noncomputable def value (A P : DGraph V) (d : ℕ) :=
  ∑ i, ∑ j, if P i j then gain A d i j else 0

variable {G A P R : DGraph V} {d : ℕ}

theorem entries_sum (A : DGraph V) : entries A = ∑ i, ∑ j, ind (A i j) := by
  unfold entries
  simp_rw [size_sum]

theorem entries_col (A : DGraph V) : entries A = ∑ j, size (fun i => A i j) := by
  rw [entries_sum,sum_comm]
  simp_rw [size_sum]

theorem entries_pair (A : DGraph V) : entries A = size (fun e : V × V => A e.1 e.2) := by
  rw [entries_sum,size_sum,Fintype.sum_prod_type]

theorem entries_le (A : DGraph V) : entries A ≤ (Nat.card V : ℝ) ^ 2 := by
  rw [entries_pair]
  exact (size_le _).trans_eq (by rw [Nat.card_prod,Nat.cast_mul,pow_two])

theorem entries_nonneg (A : DGraph V) : 0 ≤ entries A :=
  sum_nonneg fun _ _ => size_nonneg _

theorem entries_mono (sub : Contains A P) : entries P ≤ entries A := by
  rw [entries_pair,entries_pair]
  exact size_mono fun _ h => sub _ _ h

omit [Fintype V] in
theorem toggle_subset (ha : Contains G A) (hp : Contains G P) : Contains G (toggle A P) := by
  intro i j h
  by_cases e : A i j
  · exact ha _ _ e
  · exact hp _ _ (Classical.byContradiction fun hn => h (iff_of_false e hn))

theorem energy_nonneg (A : DGraph V) (d : ℕ) : 0 ≤ energy A d :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem empty_energy (hd : d ≤ Nat.card V) :
    energy (fun _ _ : V => False) d ≤ 2 * (Nat.card V : ℝ) ^ 3 := by
  have eq : size (fun _ : V => False) = 0 := by rw [size_sum]; simp [ind]
  have le := pow_le_pow_left₀ (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_le.mpr hd) 2
  simp only [energy,row,col,eq,zero_sub,neg_sq,sum_const,card_univ,nsmul_eq_mul,
    ← Nat.card_eq_fintype_card]
  linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (Nat.card V))]

/-- Gain equals the inner product of the current deviations with the
correction to any exact factor, with the sign at each flipped position. -/
theorem value_diff (A : DGraph V) (reg : Regular R d) :
    value A (fun i j => ¬ (A i j ↔ R i j)) d = energy A d := by
  let E := fun i j => ind (A i j) - ind (R i j)
  have eq : ∀ i j, @ite ℝ (¬ (A i j ↔ R i j)) (Classical.propDecidable _) (gain A d i j) 0 =
      E i j * row A d i + E i j * col A d j := by
    intro i j
    by_cases a : A i j <;> by_cases r : R i j <;> simp [E,ind,gain,sign,a,r]
    ring
  have rows : ∀ i, ∑ j, E i j = row A d i := by
    intro i
    unfold E row
    rw [sum_sub_distrib,← size_sum,← size_sum,size_nat (R i),(reg i).1]
  have cols : ∀ j, ∑ i, E i j = col A d j := by
    intro j
    unfold E col
    rw [sum_sub_distrib,← size_sum,← size_sum,size_nat (fun i => R i j),(reg j).2]
  unfold value energy
  simp_rw [eq,sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sum_mul,rows,pow_two]
  · rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_mul,cols,pow_two]

theorem high_gain (A : DGraph V) (hd : d ≤ Nat.card V) (i j : V) :
    gain A d i j ≤ 2 * Nat.card V := by
  have hr := size_le (A i)
  have hc := size_le (fun a => A a j)
  have sr := size_nonneg (A i)
  have sc := size_nonneg (fun a => A a j)
  have le : (d : ℝ) ≤ Nat.card V := Nat.cast_le.mpr hd
  have nn : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  unfold gain sign row col
  split <;> linarith

/-- Every insertion or deletion is charged on both copies. -/
theorem energy_change (A P : DGraph V) (d : ℕ) :
    energy (toggle A P) d = energy A d - 2 * value A P d +
      (∑ i, (row (toggle A P) d i - row A d i) ^ 2) +
      (∑ j, (col (toggle A P) d j - col A d j) ^ 2) := by
  let E := fun i j => ind (toggle A P i j) - ind (A i j)
  have eq : ∀ i j, (if P i j then gain A d i j else 0) =
      -(E i j * row A d i) + -(E i j * col A d j) := by
    intro i j
    by_cases a : A i j <;> by_cases r : P i j <;> simp [toggle,E,ind,gain,sign,a,r]
    ring
  have rows : ∀ i, ∑ j, E i j = row (toggle A P) d i - row A d i := by
    intro i; unfold E row
    rw [sum_sub_distrib,← size_sum,← size_sum]; ring
  have cols : ∀ j, ∑ i, E i j = col (toggle A P) d j - col A d j := by
    intro j; unfold E col
    rw [sum_sub_distrib,← size_sum,← size_sum]; ring
  have lines : ∀ (f g : V → ℝ) (M : Flow V), (∀ i, ∑ j, M i j = f i - g i) →
      ∑ i, f i ^ 2 = (∑ i, g i ^ 2) - 2 * (∑ i, ∑ j, -(M i j * g i)) + ∑ i, (f i - g i) ^ 2 := by
    intro f g M h
    rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [sum_neg_distrib,← sum_mul,h]; ring
  have rr := lines _ _ E rows
  have cc := lines _ _ (fun j i => E i j) cols
  rw [sum_comm (f := fun j i => -(E i j * col A d j))] at cc
  unfold value energy
  simp_rw [eq,sum_add_distrib]
  linarith only [rr,cc]

end DenseHC.Factor.Approx
