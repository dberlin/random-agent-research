module

public import JointMove
public import JointTriple
public import JointBridge

@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint
open Classical Finset

variable {m : ℕ} {X : Fin m → Type} [∀ a, Fintype (X a)] {K : Type} [Field K]
  {T : Fin m → ℕ} {idx : ∀ a, X a → ℕ} {f : (∀ a, X a) → K} {c : Fin m → Fin m}

/-- A product restriction cannot increase the rank across any physical cut. -/
theorem cell_le (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K)
    (c : Fin m → Fin m) (S : Finset (Fin m)) :
    (fullCut (cellPart T idx f c) S).rank ≤ (fullCut f S).rank := by
  let A := {x : ∀ a, X a // ∀ a ∈ S, x a ∈ band T idx a (c a)}
  let B := {y : ∀ a, X a // ∀ a ∉ S, y a ∈ band T idx a (c a)}
  let u : A → ∀ a, X a := Subtype.val
  let v : B → ∀ a, X a := Subtype.val
  let D := fullCut (cellPart T idx f c) S
  have support (x y) (h : D x y ≠ 0) : x ∈ Set.range u ∧ y ∈ Set.range v := by
    have hit : InCell T idx c (fun a => if a ∈ S then x a else y a) := by
      by_contra bad
      exact h (ite_eq_right bad)
    exact ⟨⟨⟨x,fun a ha => by simpa only [ite_eq_left ha] using hit a⟩,rfl⟩,
      ⟨⟨y,fun a ha => by simpa only [ite_eq_right ha] using hit a⟩,rfl⟩⟩
  have eq : D.submatrix u v = (fullCut f S).submatrix u v := by
    ext x y
    apply ite_eq_left
    intro a
    by_cases h : a ∈ S
    · simpa only [ite_eq_left h] using x.property a h
    · simpa only [ite_eq_right h] using y.property a h
  rw [rank_on_support D u v support, eq]
  exact Matrix.rank_submatrix_le _ _ _

/-- The two ranks use all unused axes in their columns. -/
def CutAt (T : Fin m → ℕ) (idx : ∀ a, X a → ℕ) (f : (∀ a, X a) → K) (i x y : ℕ) : Prop :=
  i < m ∧ ∃ c ∈ cells T idx f, ∃ S : Finset (Fin m),
    x = sideRank (cellPart T idx f c) (Tuple.sort c) (i+1) S ∧
    y = sideRank (cellPart T idx f c) (Tuple.sort c) (i+1) Sᶜ

theorem cell_side_move (j : Fin m) (S : Finset (Fin m)) {H : ℕ}
    (size : Fintype.card ↥(band T idx (Tuple.sort c j) (c (Tuple.sort c j))) ≤ H) :
    let r := sideRank (cellPart T idx f c) (Tuple.sort c)
    Move H (r j.val S) (r j.val Sᶜ) (r (j.val+1) S) (r (j.val+1) Sᶜ) := by
  apply side_move _ _ _ _ _ size
  intro x hx
  by_contra bad
  exact hx (ite_eq_right fun h : InCell T idx c x => bad (h _))

/-- An actual low subset in a projected cell, split according to the last
low coordinate in this cell's own ordering. -/
theorem cell_projected (hc : c ∈ cells T idx f) {i H w : ℕ} (h : i+1 < m)
    (S : Finset (Fin m))
    (size : Fintype.card ↥(band T idx (Tuple.sort c ⟨i+1,h⟩) (c (Tuple.sort c ⟨i+1,h⟩))) ≤ H)
    (span : (fullCut (cellPart T idx f c) (firstAxes (Tuple.sort c) (i+2))).rank ≤ w) :
    Projected (CutAt T idx f) i H w (sideRank (cellPart T idx f c) (Tuple.sort c) (i+2) S) := by
  let g := cellPart T idx f c
  let σ := Tuple.sort c
  let r := sideRank g σ
  have prev (A : Finset (Fin m)) : CutAt T idx f i (r (i+1) A) (r (i+1) Aᶜ) :=
    ⟨by omega,c,hc,A,rfl,rfl⟩
  rcases cell_side_move (f:=f) ⟨i+1,h⟩ S size with ⟨same,_⟩ | ⟨same,step⟩
  · exact ⟨_,_,prev S,Or.inl same⟩
  refine ⟨_,_,prev Sᶜ,Or.inr ⟨by rw [compl_compl]; exact step,?_⟩⟩
  let I := firstAxes σ (i+2)
  have disj : Disjoint (S ∩ I) (Sᶜ ∩ I) := by
    exact disjoint_left.mpr fun _ ha hb => (mem_compl.mp (mem_inter.mp hb).1) (mem_inter.mp ha).1
  have union : S ∩ I ∪ Sᶜ ∩ I = I := by ext; simp; tauto
  have b : (fullCut g (S ∩ I)).rank ≤ (fullCut g (Sᶜ ∩ I)).rank * (fullCut g (S ∩ I ∪ Sᶜ ∩ I)).rank :=
    grouped_rank g _ _ disj
  rw [union] at b
  change r (i+2) Sᶜ = r (i+1) Sᶜ at same
  exact b.trans (Nat.mul_le_mul same.le span)

#check cell_le
#print axioms cell_le
#check cell_side_move
#print axioms cell_side_move
#check cell_projected
#print axioms cell_projected
end SliceCore.Block.Joint
