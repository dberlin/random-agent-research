module

public import DenseHCUnit

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type} [Fintype I] {p : Labels V I} {Q : DGraph V}

noncomputable def surplus (p : Labels V I) (Q : DGraph V) :=
  ∑ v, max (charge p Q v) 0

theorem surplus_nonneg (p : Labels V I) (Q : DGraph V) : 0 ≤ surplus p Q :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem surplus_cut [Fintype V] (p : Labels V I) (Q : DGraph V) :
    surplus p Q = deficit p Q (fun v => 0 < charge p Q v) := by
  rw [deficit_sum]
  apply sum_congr rfl
  intro i _
  split
  · rename_i h; exact max_eq_left h.le
  · rename_i h; exact max_eq_right (le_of_not_gt h)

omit [Fintype I] in
theorem deficit_le_cross [Fintype V] {W : Flow V} {C : ℝ} (h : Flow.Uniform W C)
    (hq : Partial Q) (p : Labels V I) (S : I → Prop) :
    deficit p Q S ≤ Flow.crossing W p + arcCount Q := by
  rw [deficit_cut hq,h.cut]
  have le : Flow.rect W (fun i => S (p.row i)) (fun j => ¬ S (p.col j)) ≤ Flow.crossing W p := by
    apply Flow.total_mono h.nonneg
    intro i j e he
    exact e.2 (he ▸ e.1)
  have nn : 0 ≤ Flow.rect W (fun i => ¬ S (p.row i)) (fun j => S (p.col j)) :=
    Flow.total_nonneg h.nonneg _
  have nn' : 0 ≤ tally Q (fun i j => S (p.row i) ∧ ¬ S (p.col j)) := size_nonneg _
  linarith [tally_le Q (fun i j => ¬ S (p.row i) ∧ S (p.col j))]

omit [Fintype I] in
theorem deficit_all [Fintype V] (p : Labels V I) (hq : Partial Q) :
    deficit p Q (fun _ => True) = 0 := by
  rw [deficit_cut hq]
  simp

theorem balanced_of_no_positive [Fintype V] (hq : Partial Q)
    (none : ∀ v, ¬ 0 < charge p Q v) : Balanced p Q := by
  apply (balanced_iff _ _).mpr
  have z := deficit_all p hq
  rw [deficit_sum] at z
  simp only [ite_true] at z
  intro i
  apply le_antisymm (le_of_not_gt (none i))
  by_contra! neg
  have lt : ∑ v, charge p Q v < 0 := sum_neg' (fun v _ => le_of_not_gt (none v))
    ⟨i,mem_univ _,neg⟩
  exact (ne_of_lt lt) z

omit [Fintype I] in
theorem unit_gap {A B : V → Prop} (h : 0 < size A - size B) : 1 ≤ size A - size B := by
  rw [size_nat,size_nat,sub_pos] at h
  rw [le_sub_iff_add_le,size_nat,size_nat]
  have le := Nat.succ_le_of_lt (Nat.cast_lt.mp h)
  rw [Nat.succ_eq_add_one,add_comm] at le
  exact_mod_cast le

namespace Phase
variable {d : Phase V I} {W : DGraph V} {a b : I} {R : ℕ}

theorem Witness.progress (w : d.Witness Q a b R W) (pa : 0 < charge d.child Q a)
    (nb : charge d.child Q b < 0) : surplus d.child W + 1 = surplus d.child Q := by
  have diff : a ≠ b := fun e => (ne_of_lt ((e ▸ pa : 0 < charge d.child Q b).trans nb)) rfl
  have ha : 1 ≤ charge d.child Q a := unit_gap pa
  have hb : charge d.child Q b ≤ -1 := by
    unfold charge deficit at nb ⊢
    rw [sub_neg] at nb
    linarith [unit_gap (sub_pos.mpr nb)]
  have eq : ∀ v, max (charge d.child W v) 0 + ind (a = v) = max (charge d.child Q v) 0 := by
    intro v
    have e : charge d.child W v = charge d.child Q v - ind (a = v) + ind (b = v) :=
      w.delta (fun i => i = v)
    rw [e]
    by_cases va : a = v
    · subst v
      simp only [ind,ite_true,ite_eq_right diff.symm,add_zero]
      rw [max_eq_left (by linarith : 0 ≤ charge d.child Q a - 1),max_eq_left pa.le]
      ring
    by_cases vb : b = v
    · subst v
      simp only [ind,ite_eq_right va,ite_true,sub_zero,add_zero]
      rw [max_eq_right (by linarith : charge d.child Q b + 1 ≤ 0),max_eq_right nb.le]
    · simp [ind,va,vb]
  have one : ∑ v, ind (a = v) = 1 := by simp [ind]
  unfold surplus
  rw [← one,← sum_add_distrib]
  exact sum_congr rfl fun v _ => eq v

variable [Fintype V]

/-- Potential accounts in advance for every future unit, including the current
one. Only a bound on *committed* forests enters the numerical room estimate. -/
theorem finish {M : ℝ} (valid : d.Valid Q) (cost : arcCount Q + R * surplus d.child Q ≤ M)
    (room : ∀ F, d.Valid F → arcCount F ≤ M → ∀ i, 0 < charge d.child F i →
      ∃ j W, charge d.child F j < 0 ∧ d.Witness F i j R W) :
    ∃ F, d.Valid F ∧ Balanced d.child F ∧ arcCount F ≤ M := by
  obtain ⟨t,ht⟩ := exists_nat_gt (surplus d.child Q)
  induction t generalizing Q with
  | zero =>
    rw [Nat.cast_zero] at ht
    exact (not_lt.mpr (surplus_nonneg _ _) ht).elim
  | succ t ih =>
    have bound := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg R)
      (surplus_nonneg d.child Q))).trans cost
    by_cases ex : ∃ i, 0 < charge d.child Q i
    · obtain ⟨i,pi⟩ := ex
      obtain ⟨j,W,nj,w⟩ := room Q valid bound i pi
      have eq := w.progress pi nj
      rw [← eq,mul_add,mul_one] at cost
      rw [← eq,Nat.cast_succ] at ht
      exact ih w.valid (by linarith [w.near.cost]) (by linarith)
    · exact ⟨Q,valid,balanced_of_no_positive valid.forest.toPartial (fun i h => ex ⟨i,h⟩),bound⟩

end Phase
end DenseHC.Factor
