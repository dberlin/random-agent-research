module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace Neighbors

inductive Var where
  | raw (j : ℕ)
  | arm (b : Bool)
  | mark (i : ℕ)
  | mode
  deriving DecidableEq

abbrev Lit := Var × Bool
abbrev Clause := Finset Lit
abbrev Pool := Finset Clause
abbrev State := Var → Bool

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (a : State) (C : Clause) : Prop := ∃ l ∈ C, a l.1 = l.2
def Models (a : State) (S : Pool) : Prop := ∀ C ∈ S, Holds a C
def Minimal (S : Pool) : Prop :=
  (¬ ∃ a, Models a S) ∧ ∀ C ∈ S, ∃ a, Models a (S.erase C)

/-- The pool contains a subclause, i.e. weakening costs no cuts. -/
def Has (S : Pool) (C : Clause) : Prop := ∃ A ∈ S, A ⊆ C

/-- At most `n` binary cuts. A pool persists across a cut, so lemmas can be reused. -/
inductive Der : Pool → Pool → ℕ → Prop where
  | copy {S T n} (h : ∀ C ∈ T, Has S C) : Der S T n
  | cut {S C} (l : Lit) (h : Has S (insert l C)) (g : Has S (insert (flip l) C)) :
      Der S (insert C S) 1
  | seq {S T U n m k} (a : Der S T n) (b : Der T U m) (le : n + m ≤ k) : Der S U k

def Refutes (S : Pool) (n : ℕ) := Der S {∅} n

theorem known {C : Clause} {S : Pool} (h : C ∈ S) : Has S C := ⟨C,h,Finset.Subset.refl _⟩

theorem Has.up {S : Pool} {C D : Clause} (h : Has S C) (g : C ⊆ D) : Has S D := by
  obtain ⟨A,ha,hh⟩ := h
  exact ⟨A,ha,hh.trans g⟩

theorem Has.more {S T : Pool} {C : Clause} (h : Has S C) (g : S ⊆ T) : Has T C := by
  obtain ⟨A,ha,hh⟩ := h
  exact ⟨A,g ha,hh⟩

namespace Der
variable {S T U : Pool} {C : Clause} {n m k : ℕ}

theorem sub (h : T ⊆ S) : Der S T n := .copy fun _ hc => known (h hc)

theorem one (h : Has S C) : Der S {C} 0 := by
  apply copy
  simpa using h

theorem enlarge (d : Der S T n) (h : S ⊆ U) (le : n ≤ k) : Der U T k :=
  .seq (sub (n := 0) h) d (by omega)

theorem frame (d : Der S T n) (P : Pool) : Der (S ∪ P) (T ∪ P) n := by
  induction d with
  | copy h =>
    apply copy
    intro C hc
    rcases Finset.mem_union.mp hc with ha | ha
    · exact (h C ha).more Finset.subset_union_left
    · exact known (Finset.mem_union_right _ ha)
  | @cut S C l h g =>
    rw [Finset.insert_union]
    exact cut l (h.more Finset.subset_union_left) (g.more Finset.subset_union_left)
  | seq _ _ le ih ig => exact .seq ih ig le

theorem both (d : Der S T n) (e : Der S U m) (le : n+m ≤ k) : Der S (T ∪ U) k := by
  have a := d.frame S
  rw [Finset.union_idempotent, Finset.union_comm T S] at a
  have b := e.frame T
  rw [Finset.union_comm U T] at b
  exact .seq a b le

theorem collect {ι : Type} (I : Finset ι) (f : ι → Clause) (cost : ι → ℕ)
    (h : ∀ i ∈ I, Der S {f i} (cost i)) : Der S (I.image f) (∑ i ∈ I, cost i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.image_empty]; exact sub (Finset.empty_subset _)
  | @insert i I hi ih =>
    rw [Finset.image_insert, Finset.sum_insert hi, ← Finset.singleton_union]
    exact (h i (by simp)).both (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) le_rfl

/-- Eliminate one set of literals against units, possibly under a common guard. -/
theorem strip (D C : Clause) (h : Has S (D ∪ C))
    (g : ∀ l ∈ D, Has S (insert (flip l) C)) : Der S {C} D.card := by
  induction D using Finset.induction_on generalizing C with
  | empty => simp only [Finset.empty_union, Finset.card_empty] at *; exact one h
  | @insert l D hl ih =>
    rw [Finset.card_insert_of_notMem hl]
    have first : Der S {insert l C} D.card := by
      apply ih
      · exact h.up (by intro x hx; simp at hx ⊢; tauto)
      · intro x hx
        exact (g x (Finset.mem_insert_of_mem hx)).up (by intro y hy; simp at hy ⊢; tauto)
    have a := first.frame S
    rw [Finset.union_idempotent, Finset.singleton_union] at a
    have b : Der (insert (insert l C) S) (insert C (insert (insert l C) S)) 1 :=
      cut l (known (by simp)) ((g l (by simp)).more (Finset.subset_insert _ _))
    exact .seq a (.seq b (sub (n := 0) (by simp)) (by decide : 1+0 ≤ 1)) le_rfl

end Der

/-- A partial assignment. `none` leaves the variable live. -/
abbrev Pin := Var → Option Bool

def live (p : Pin) (C : Clause) := C.filter fun l => p l.1 = none
def survives (p : Pin) (C : Clause) := ∀ l ∈ C, p l.1 ≠ some l.2

open Classical in
noncomputable def restrict (p : Pin) (S : Pool) := (S.filter (survives p)).image (live p)

theorem projected {p : Pin} {S : Pool} {C : Clause} (h : Has S C) (s : survives p C) :
    Has (restrict p S) (live p C) := by
  classical
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨_,Finset.mem_image.mpr ⟨A,Finset.mem_filter.mpr ⟨hA,fun l hl => s l (ha hl)⟩,rfl⟩,
    Finset.filter_subset_filter _ ha⟩

theorem Der.pin {S T : Pool} {n : ℕ} (d : Der S T n) (p : Pin) :
    Der (restrict p S) (restrict p T) n := by
  classical
  induction d with
  | copy h =>
    apply Der.copy
    intro C hc
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hc
    exact projected (h A (Finset.mem_filter.mp ha).1) (Finset.mem_filter.mp ha).2
  | @cut S C l h g =>
    by_cases s : survives p C
    · have eq : restrict p (insert C S) = insert (live p C) (restrict p S) := by
        simp [restrict, Finset.filter_insert, s]
      rw [eq]
      have aux (u : Lit) (t : p u.1 ≠ some u.2) (hu : Has S (insert u C)) :
          Has (restrict p S) (live p (insert u C)) := by
        apply projected hu
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hh
        · exact t
        · exact s x hh
      have old (a : Has (restrict p S) (live p C)) :
          Der (restrict p S) (insert (live p C) (restrict p S)) 1 := by
        apply Der.copy
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hh
        · exact a
        · exact known hh
      cases e : p l.1 with
      | none =>
        apply Der.cut l
        · simpa [live, Finset.filter_insert, e] using aux l (by simp [e]) h
        · simpa [live, Finset.filter_insert, flip, e] using aux (flip l) (by simp [flip,e]) g
      | some b =>
        apply old
        by_cases hb : b = l.2
        · simpa [live, Finset.filter_insert, flip, e] using aux (flip l) (by simp [flip,e,hb]) g
        · simpa [live, Finset.filter_insert, e] using aux l (by simp [e,hb]) h
    · have eq : restrict p (insert C S) = restrict p S := by simp [restrict, Finset.filter_insert, s]
      rw [eq]; exact Der.sub (Finset.Subset.refl _)
  | seq _ _ le ih ig => exact .seq ih ig le

theorem Refutes.pin {S : Pool} {n : ℕ} (h : Refutes S n) (p : Pin) :
    Refutes (restrict p S) n := by
  classical
  have keep : survives p ∅ := by simp [survives]
  have e : restrict p {∅} = {∅} := by
    simp [restrict, Finset.filter_singleton, keep, live]
  have d := Der.pin h p
  rw [e] at d
  exact d

end Neighbors
