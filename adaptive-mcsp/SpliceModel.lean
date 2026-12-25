module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section
namespace AdaptiveMCSP
open Finset

/-- The sign of a truth-table entry. Correlations below are unnormalized. -/
def sign (x : Bool) : ℤ := if x then -1 else 1

def dot {X : Type} (s : Finset X) (f g : X → Bool) : ℤ :=
  ∑ x ∈ s, sign (f x) * sign (g x)

/-- A labelled fragment of a witness specifies the entries it reads. -/
def Clean {X A V : Type} [Fintype X] (f : A → X → Bool)
    (mask : V → A → Finset X) (q : ℕ) (s : Finset A) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ v, (q : ℤ) * |dot (mask v a) (f a) (f b)| ≤ Fintype.card X

end AdaptiveMCSP
