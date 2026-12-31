module

public import DenseHCProtectedStart

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type}

/-- One phase may use just the cross-child links of a common parent. Rows and
columns are tested separately; their physical vertices need not have the same
parent at the unused end. -/
structure Phase (V I : Type) where
  child : Labels V I
  parent : I → I
  W : Flow V
  base : DGraph V
  frozen : Finset V
  covers : ∀ i j, base i j → i ∈ frozen ∧ j ∈ frozen

namespace Phase
variable (d : Phase V I)

def New (i j : V) := i ∉ d.frozen ∧ j ∉ d.frozen ∧ 0 < d.W i j ∧
  d.parent (d.child.row i) = d.parent (d.child.col j) ∧ d.child.row i ≠ d.child.col j

structure Valid (Q : DGraph V) : Prop where
  forest : Forest Q
  old : Contains Q d.base
  allowed : ∀ i j, Q i j → d.base i j ∨ d.New i j

variable {d} {Q W : DGraph V} {i j : V}

theorem Valid.freeze (h : d.Valid Q) : Frozen d.base Q d.frozen := by
  intro x y ht
  exact ⟨h.old x y,fun he => (h.allowed x y he).resolve_right fun hn =>
    ht.elim hn.1 hn.2.1⟩

theorem Valid.rowNew (h : d.Valid Q) (hi : i ∉ d.frozen) (e : Q i j) : d.New i j :=
  (h.allowed i j e).resolve_left fun h' => hi (d.covers _ _ h').1

theorem Valid.colNew (h : d.Valid Q) (hj : j ∉ d.frozen) (e : Q i j) : d.New i j :=
  (h.allowed i j e).resolve_left fun h' => hj (d.covers _ _ h').2

theorem Valid.delete (h : d.Valid Q) (hi : i ∉ d.frozen) (j : V) : d.Valid (dropArc Q i j) := by
  refine ⟨h.forest.drop i j,?_,fun a b e => h.allowed a b e.1⟩
  intro a b e
  refine ⟨h.old _ _ e,?_⟩
  intro eq
  have ha : a = i := congrArg Prod.fst eq
  exact hi (ha ▸ (d.covers _ _ e).1)

theorem Valid.insert (h : d.Valid Q) (e : d.New i j) (hi : EndRow Q i) (hj : StartCol Q j)
    (ne : i ≠ j) (safe : StartCol Q i ∨ EndRow Q j) : d.Valid (addArc Q i j) := by
  refine ⟨h.forest.add hi hj ne safe,fun x y he => Or.inl (h.old x y he),?_⟩
  rintro a b (he|⟨rfl,rfl⟩)
  · exact h.allowed _ _ he
  · exact Or.inr e

end Phase

/-- Record the sets of disturbed rows and columns separately. Each edit costs
at most one in each set, even if two edits cancel each other. -/
structure Nearby (Q W : DGraph V) (r : ℕ) : Prop where
  cost : arcCount W ≤ arcCount Q + r
  edits : ∃ A B : Finset V, A.card ≤ r ∧ B.card ≤ r ∧
    ∀ i j, i ∉ A ∨ j ∉ B → (W i j ↔ Q i j)

namespace Nearby
variable {Q W F : DGraph V} {r s : ℕ}

theorem refl (Q : DGraph V) (r : ℕ) : Nearby Q Q r :=
  ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),∅,∅,by simp,by simp,fun _ _ _ => Iff.rfl⟩

theorem mono (h : Nearby Q W r) (le : r ≤ s) : Nearby Q W s := by
  obtain ⟨A,B,ha,hb,he⟩ := h.edits
  exact ⟨h.cost.trans (add_le_add le_rfl (Nat.cast_le.mpr le)),A,B,ha.trans le,hb.trans le,he⟩

theorem edit (h : Nearby Q W r) (i j : V) (one : arcCount F ≤ arcCount W + 1)
    (e : ∀ x y, (x,y) ≠ (i,j) → (F x y ↔ W x y)) : Nearby Q F (r + 1) := by
  obtain ⟨A,B,ha,hb,he⟩ := h.edits
  refine ⟨?_,insert i A,insert j B,(card_insert_le _ _).trans (Nat.succ_le_succ ha),
    (card_insert_le _ _).trans (Nat.succ_le_succ hb),?_⟩
  · rw [Nat.cast_add,Nat.cast_one]; linarith [h.cost]
  · intro x y hxy
    simp only [mem_insert,not_or] at hxy
    have ne : (x,y) ≠ (i,j) := fun eq =>
      hxy.elim (fun hx => hx.1 (congrArg Prod.fst eq)) (fun hy => hy.1 (congrArg Prod.snd eq))
    exact (e x y ne).trans (he _ _ (hxy.imp And.right And.right))

variable [Fintype V]

theorem add (h : Nearby Q W r) (i j : V) : Nearby Q (addArc W i j) (r + 1) := by
  apply h.edit i j (arc_add _ _ _)
  intro x y hxy
  exact ⟨fun e => e.resolve_right (fun he => hxy (Prod.ext he.1 he.2)),Or.inl⟩

theorem drop (h : Nearby Q W r) (i j : V) : Nearby Q (dropArc W i j) (r + 1) := by
  apply h.edit i j
  · have le : arcCount (dropArc W i j) ≤ arcCount W := size_mono fun _ he => he.1
    linarith
  · exact fun _ _ ne => ⟨And.left,fun he => ⟨he,ne⟩⟩

end Nearby

namespace Phase

/-- Separate witnesses, not one simultaneous edit. The equality is imposed
on every cut, which makes unit cancellation independent of label numbering. -/
structure Witness (d : Phase V I) (Q : DGraph V) (p v : I) (r : ℕ) (W : DGraph V) : Prop where
  valid : d.Valid W
  near : Nearby Q W r
  delta : ∀ S, deficit d.child W S = deficit d.child Q S - ind (S p) + ind (S v)

variable {d : Phase V I} {Q W : DGraph V} {p v : I} {r s : ℕ}

theorem Witness.self (h : d.Valid Q) (p : I) (r : ℕ) : d.Witness Q p p r Q :=
  ⟨h,Nearby.refl Q r,fun _ => by ring⟩

theorem Witness.mono (h : d.Witness Q p v r W) (le : r ≤ s) : d.Witness Q p v s W :=
  ⟨h.valid,h.near.mono le,h.delta⟩

theorem Witness.delete [Fintype V] (h : d.Witness Q p v r W) {i j : V} (e : W i j)
    (hi : i ∉ d.frozen) (eq : d.child.col j = v) :
    d.Witness Q p (d.child.row i) (r + 1) (dropArc W i j) ∧ EndRow (dropArc W i j) i := by
  refine ⟨⟨h.valid.delete hi j,h.near.drop i j,?_⟩,(drop_free h.valid.forest.toPartial e).1⟩
  intro S
  rw [deficit_drop _ _ h.valid.forest.toPartial e, h.delta, eq]
  ring

theorem Witness.insert [Fintype V] (h : d.Witness Q p v r W) {i j : V} (e : d.New i j)
    (eq : d.child.row i = v) (hi : EndRow W i) (hj : StartCol W j)
    (ne : i ≠ j) (safe : StartCol W i ∨ EndRow W j) :
    d.Witness Q p (d.child.col j) (r + 1) (addArc W i j) := by
  refine ⟨h.valid.insert e hi hj ne safe,h.near.add i j,?_⟩
  intro S
  rw [deficit_add _ _ hi hj,h.delta,eq]
  ring

end Phase
end DenseHC.Factor
