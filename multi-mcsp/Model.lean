module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Multi
noncomputable section
open Finset
open scoped Classical

variable {V D : Type}

/-- Rows consist of the guard bit and the set of data bits which are one. -/
abbrev Table (D : Type) := Bool → Finset D → Prop

def guard (D : Type) : Table D := fun b _ => b = true
def mono (s : Finset D) : Table D := fun _ r => s ⊆ r
def both (f g : Table D) : Table D := fun b r => f b r ∧ g b r
def either (f g : Table D) : Table D := fun b r => f b r ∨ g b r
def neg (f : Table D) : Table D := fun b r => ¬ f b r

def Free (f : Table D) : Prop :=
  f = guard D ∨ ∃ i : D, f = mono {i}

def Has (W : Finset (Table D)) (f : Table D) : Prop := Free f ∨ f ∈ W

inductive Step (W : Finset (Table D)) : Table D → Prop where
  | conj {f g} : Has W f → Has W g → Step W (both f g)
  | disj {f g} : Has W f → Has W g → Step W (either f g)
  | inv {f} : Has W f → Step W (neg f)

/-- A straight-line program, most recent gate first. Wires carry their full truth tables. -/
inductive Program : List (Table D) → Prop where
  | nil : Program []
  | cons {l f} : Program l → Step l.toFinset f → Program (f :: l)

def Fits (T : Finset (Table D)) (s : ℕ) : Prop :=
  ∃ l : List (Table D), Program l ∧ l.length ≤ s ∧ ∀ f ∈ T, Has l.toFinset f

def Separates (S : V → Finset D) : Prop :=
  ∀ (v : V) (B : Finset V), B.card ≤ 4 → v ∉ B → ¬ S v ⊆ B.biUnion S

def Graph (E : Finset (Finset V)) : Prop := ∀ e ∈ E, e.card = 2

def Cover (E : Finset (Finset V)) (C : Finset V) : Prop := ∀ e ∈ E, ∃ v ∈ e, v ∈ C

def edge (S : V → Finset D) (e : Finset V) : Table D := both (guard D) (mono (e.biUnion S))

def targets (S : V → Finset D) (A : Finset (Finset D)) (E : Finset (Finset V)) :=
  A.image mono ∪ E.image (edge S)

/-- The auxiliary outputs form an AND dictionary, with no free or cross-label rows. -/
structure Dictionary (S : V → Finset D) (A : Finset (Finset D)) : Prop where
  small : ∀ a ∈ A, 2 ≤ a.card
  localize : ∀ a ∈ A, ∃ v, a ⊆ S v
  complete : ∀ v, (S v).card ≤ 1 ∨ S v ∈ A
  split : ∀ a ∈ A, ∃ b c : Finset D, b ∪ c = a ∧ b.card < a.card ∧ c.card < a.card ∧
    (b.card ≤ 1 ∨ b ∈ A) ∧ (c.card ≤ 1 ∨ c ∈ A)

end
end Multi
