module

public import DenseHCExposure
public import DenseHCFlowLabels

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type}

/-- Deficit of a label cut, expressed in free copies. This sign convention
is (target divergence) minus (current divergence). -/
noncomputable def deficit (p : Labels V I) (F : DGraph V) (S : I → Prop) : ℝ :=
  size (fun i => EndRow F i ∧ S (p.row i)) - size (fun j => StartCol F j ∧ S (p.col j))

noncomputable def charge (p : Labels V I) (F : DGraph V) (i : I) :=
  deficit p F (fun j => j = i)

theorem balanced_iff (p : Labels V I) (F : DGraph V) :
    Balanced p F ↔ ∀ i, charge p F i = 0 := by
  simp only [Balanced, charge, deficit, size, sub_eq_zero, Nat.cast_inj, FreeR, FreeC]

theorem deficit_map {J : Type} (p : Labels V I) (F : DGraph V) (g : I → J) (S : J → Prop) :
    deficit (p.map g) F S = deficit p F (fun i => S (g i)) := rfl

variable [Fintype V]

theorem size_fibers [Fintype I] (X : V → Prop) (r : V → I) (P : I → Prop) :
    size (fun i => X i ∧ P (r i)) = ∑ a, if P a then size (fun i => X i ∧ r i = a) else 0 := by
  simp_rw [size_sum]
  have eq : ∀ a, (if P a then ∑ i, ind (X i ∧ r i = a) else 0) =
      ∑ i, if r i = a then ind (X i ∧ P (r i)) else 0 := by
    intro a
    by_cases ha : P a
    · rw [ite_eq_left ha]
      apply sum_congr rfl
      intro i _
      by_cases h : r i = a <;> simp [h,ha,ind]
    · rw [ite_eq_right ha]
      symm
      exact sum_eq_zero fun i _ => by by_cases h : r i = a <;> simp [h,ha,ind]
  simp_rw [eq]
  rw [sum_comm (s := (univ : Finset I))]
  simp

theorem deficit_sum [Fintype I] (p : Labels V I) (F : DGraph V) (S : I → Prop) :
    deficit p F S = ∑ i, if S i then charge p F i else 0 := by
  rw [deficit, size_fibers (EndRow F) p.row S, size_fibers (StartCol F) p.col S,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ha : S a <;> simp [ha,charge,deficit]

theorem Balanced.zero [Fintype I] {p : Labels V I} {F : DGraph V} (h : Balanced p F)
    (S : I → Prop) : deficit p F S = 0 := by
  simp [deficit_sum,(balanced_iff _ _).mp h]

/-- A partial permutation's occupied rows and columns can be counted by arcs. -/
noncomputable def tally (F : DGraph V) (P : V → V → Prop) :=
  size (fun e : V × V => F e.1 e.2 ∧ P e.1 e.2)

theorem tally_le (F : DGraph V) (P : V → V → Prop) : tally F P ≤ arcCount F :=
  size_mono fun _ h => h.1

theorem tally_split (F : DGraph V) (P Q : V → V → Prop) :
    tally F P = tally F (fun i j => P i j ∧ Q i j) + tally F (fun i j => P i j ∧ ¬ Q i j) := by
  have e := size_partition (fun ij : V × V => F ij.1 ij.2 ∧ P ij.1 ij.2)
    (fun ij => Q ij.1 ij.2)
  simpa only [tally,and_assoc] using e.symm

theorem Partial.tails {F : DGraph V} (h : Partial F) (X : V → Prop) :
    size (fun i => EndRow F i ∧ X i) + tally F (fun i _ => X i) = size X := by
  let A := fun e : V × V => F e.1 e.2 ∧ X e.1
  let B := fun i => X i ∧ ¬ EndRow F i
  let f : Subtype A → Subtype B := fun e => ⟨e.val.1,e.2.2, fun h' => h' _ e.2.1⟩
  have bij : Function.Bijective f := by
    constructor
    · intro a b he
      have eq : a.val.1 = b.val.1 := congrArg Subtype.val he
      apply Subtype.ext
      exact Prod.ext eq (h.row (eq ▸ a.2.1) b.2.1)
    · rintro ⟨i,hi,hn⟩
      simp only [EndRow,not_forall,not_not] at hn
      obtain ⟨j,hj⟩ := hn
      exact ⟨⟨(i,j),hj,hi⟩,rfl⟩
  have eq : tally F (fun i _ => X i) = size B := by
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr (Equiv.ofBijective f bij))
  rw [eq, size_eq (X := fun i => EndRow F i ∧ X i) (Y := fun i => X i ∧ EndRow F i)
    (fun _ => and_comm)]
  exact size_partition X _

theorem Partial.heads {F : DGraph V} (h : Partial F) (Y : V → Prop) :
    size (fun j => StartCol F j ∧ Y j) + tally F (fun _ j => Y j) = size Y := by
  let T : DGraph V := fun i j => F j i
  have ht : Partial T := ⟨fun e g => h.col e g, fun e g => h.row e g⟩
  have he : tally T (fun i _ => Y i) = tally F (fun _ j => Y j) := by
    let A := fun e : V × V => T e.1 e.2 ∧ Y e.1
    let B := fun e : V × V => F e.1 e.2 ∧ Y e.2
    let swap : Subtype A ≃ Subtype B :=
      ⟨fun i => ⟨i.val.swap,i.2⟩,fun i => ⟨i.val.swap,i.2⟩,fun _ => rfl,fun _ => rfl⟩
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.card_congr swap)
  rw [← he]
  exact ht.tails Y

theorem deficit_cut {F : DGraph V} (hf : Partial F) (p : Labels V I) (S : I → Prop) :
    deficit p F S = size (fun i => S (p.row i)) - size (fun j => S (p.col j)) -
      tally F (fun i j => S (p.row i) ∧ ¬ S (p.col j)) +
      tally F (fun i j => ¬ S (p.row i) ∧ S (p.col j)) := by
  let X := fun i => S (p.row i)
  let Y := fun j => S (p.col j)
  have hr := hf.tails X
  have hc := hf.heads Y
  rw [tally_split F _ (fun _ j => Y j)] at hr
  rw [tally_split F _ (fun i _ => X i)] at hc
  have comm : ∀ P Q : V → V → Prop, tally F (fun i j => P i j ∧ Q i j) =
      tally F (fun i j => Q i j ∧ P i j) := fun _ _ => size_eq fun _ => and_congr Iff.rfl and_comm
  rw [comm (fun _ j => Y j) (fun i _ => X i), comm (fun _ j => Y j) (fun i _ => ¬ X i)] at hc
  unfold X Y at hr hc
  unfold deficit
  linarith

end DenseHC.Factor
