module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! A tensor is its coefficient table. Each slice has one labelled slot and an
arbitrary partner which is insensitive to that slot. Slot lists may be empty. -/
@[expose] public section
namespace SliceCore

variable {I V F : Type} [Field F]

structure Decomp (T : (I → V) → F) (k : ℕ) where
  slot : Fin k → I
  factor : Fin k → V → F
  rest : Fin k → (I → V) → F
  away : ∀ j x y, (∀ i, i ≠ slot j → x i = y i) → rest j x = rest j y
  eq_sum : ∀ x, T x = ∑ j, factor j (x (slot j)) * rest j x

def HasRank (T : (I → V) → F) (k : ℕ) : Prop :=
  Nonempty (Decomp T k) ∧ ∀ l, Nonempty (Decomp T l) → k ≤ l

def common (T : (I → V) → F) (k : ℕ) (i : I) : Submodule F (V → F) :=
  Submodule.span F {f | ∃ (D : Decomp T k) (j : Fin k), D.slot j = i ∧ D.factor j = f}

end SliceCore
