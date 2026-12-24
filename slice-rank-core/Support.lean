module

public import Model
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace SliceCore

variable {I V : Type}

/-- Every active label has a fixed part. Inactive labels pad the coordinate sets. -/
structure Support (I V : Type) where
  part : V → I
  edges : Finset (I → V)
  placed : ∀ x ∈ edges, ∀ i, part (x i) = i

def Support.Covers (G : Support I V) (C : Finset V) : Prop :=
  ∀ x ∈ G.edges, ∃ i, x i ∈ C

def Support.Ordered (G : Support I V) : Prop :=
  ∃ w : V → ℤ, ∀ x ∈ G.edges, ∀ y ∈ G.edges, x ≠ y → ∃ i, w (x i) < w (y i)

noncomputable def Support.table (G : Support I V) (F : Type) [Field F] (x : I → V) : F := by
  classical
  exact if x ∈ G.edges then 1 else 0

/-- Every marked vertex can be the only selected vertex on one edge of an optimum. -/
def Support.Critical (G : Support I V) (k : ℕ) (v : V) : Prop :=
  ∃ C : Finset V, C.card = k ∧ G.Covers C ∧ v ∈ C ∧
    ∃ x ∈ G.edges, ∀ i, x i ∈ C → x i = v

end SliceCore
