module

public import Lower

@[expose] public section
noncomputable section
namespace SliceCore
open Finset Classical

/-- Every cover pays for `b` unmarked vertices and at least `b+1` in all.
Any prescribed mark fits into an optimum. -/
structure Menu (r b : ℕ) (J V : Type) where
  graph : Support (Fin (r+1)) V
  ord : graph.Ordered
  mark : J → V
  last : ∀ j, graph.part (mark j) = Fin.last r
  inj : Function.Injective mark
  base : ∀ C, graph.Covers C → ∃ D : Finset V, D ⊆ C ∧ b ≤ D.card ∧ ∀ j, mark j ∉ D
  lower : ∀ C, graph.Covers C → b+1 ≤ C.card
  pick : ∀ j, ∃ C : Finset V, graph.Covers C ∧ mark j ∈ C ∧ C.card ≤ b+1

namespace Menu
variable {r b : ℕ} {J V : Type}

abbrev Label (r : ℕ) (J V : Type) := Fin r × (J ⊕ V)
abbrev Outer (r : ℕ) (J V : Type) := Guard.Vertex (Fin (r+1)) (Label r J V)

def x (i : Fin r) (j : J) : Outer r J V := .inl (i, .inl j)
def y (i : Fin r) (v : V) : Outer r J V := .inl (i, .inr v)

def row (e : Fin r → J) : Fin (r+1) → Option (Label r J V) :=
  fun t => if h : t.val < r then some (⟨t.val, h⟩, .inl (e ⟨t.val, h⟩)) else none

def w (e : Fin r → J) : Outer r J V := .inr (row e, Fin.last r)

def linkRow (M : Menu r b J V) (i : Fin r) (j : J) :
    Fin (r+1) → Option (Label r J V) := fun t =>
  if t = i.castSucc then some (i, .inl j)
  else if t = Fin.last r then some (i, .inr (M.mark j)) else none

/-- Internal edges stay on all axes. Only the new edges have private fillers. -/
inductive Edge (M : Menu r b J V) : (Fin (r+1) → Outer r J V) → Prop where
  | prim (e : Fin r → J) : Edge M (Guard.complete (row e))
  | link (i j) : Edge M (Guard.complete (linkRow M i j))
  | inner (i a) (ha : a ∈ M.graph.edges) : Edge M (fun t => y i (a t))

/-- The constraints left after replacing private fillers by real endpoints. -/
structure Paid (M : Menu r b J V) (C : Finset (Outer r J V)) : Prop where
  prim : ∀ e : Fin r → J, (∃ i, x i (e i) ∈ C) ∨ w e ∈ C
  link : ∀ i j, x i j ∈ C ∨ y i (M.mark j) ∈ C
  inner : ∀ i a, a ∈ M.graph.edges → ∃ t, y i (a t) ∈ C

end Menu
end SliceCore
