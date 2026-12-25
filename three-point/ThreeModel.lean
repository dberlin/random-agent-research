module
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Tauto

@[expose] public section
namespace ThreePoint
open Finset
open scoped Classical
noncomputable section

abbrev Point (I : Type) := I → Bool
abbrev Wire (I : Type) := Point I → Bool
variable {I : Type}

def input (i : I) : Wire I := fun x => x i

def Signed (f g : Wire I) : Prop := ∃ b : Bool, ∀ x, f x = (g x ^^ b)

theorem Signed.refl (f : Wire I) : Signed f f := ⟨false, by simp⟩

theorem Signed.symm {f g : Wire I} (h : Signed f g) : Signed g f := by
  obtain ⟨b,h⟩ := h
  exact ⟨b, fun x => by rw [h]; cases g x <;> cases b <;> rfl⟩

theorem Signed.trans {f g h : Wire I} (e : Signed f g) (d : Signed g h) : Signed f h := by
  obtain ⟨a,e⟩ := e
  obtain ⟨b,d⟩ := d
  exact ⟨b ^^ a, fun x => by rw [e,d]; cases h x <;> cases b <;> cases a <;> rfl⟩

structure Gate (I : Type) where
  left : Wire I
  right : Wire I
  op : Bool → Bool → Bool

def Gate.val (g : Gate I) : Wire I := fun x => g.op (g.left x) (g.right x)

/-- Wire names are their truth tables. A previous output can be reused at either sign. -/
def Avail (L : List (Gate I)) (f : Wire I) : Prop :=
  (∃ b, ∀ x, f x = b) ∨ (∃ i, Signed f (input i)) ∨ ∃ g ∈ L, Signed f g.val

/-- Straight-line program, most recent gate first. -/
inductive Program : List (Gate I) → Prop where
  | nil : Program []
  | cons {L : List (Gate I)} {g : Gate I} : Program L → Avail L g.left → Avail L g.right →
      Program (g :: L)

def Fits (f : Wire I) (s : ℕ) : Prop := ∃ L : List (Gate I), Program L ∧ Avail L f ∧ L.length ≤ s

def triple (x y z : Point I) : Wire I := fun u => decide (u = x ∨ u = y ∨ u = z)

def Branch (x y z : Point I) (i : I) : Prop := x i ≠ y i ∧ y i = z i

def Star (x y z : Point I) : Prop :=
  (∃ i, Branch x y z i) ∧ (∃ i, Branch y z x i) ∧ (∃ i, Branch z x y i)

def Full (x y z : Point I) : Prop := ∀ i, ¬ (x i = y i ∧ y i = z i)

def spanSize [Fintype I] (x y z : Point I) : ℕ :=
  (univ.filter fun i => ¬ (x i = y i ∧ y i = z i)).card

def price [Fintype I] (x y z : Point I) : ℕ :=
  Fintype.card I + spanSize x y z - 3 + if Star x y z then 1 else 0

#check Fits
#check price
#print axioms Signed.trans
end
end ThreePoint
