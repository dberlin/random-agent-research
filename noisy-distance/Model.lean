module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace Noise
noncomputable section
open Finset
open scoped Classical

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Cube (V : Type) := V → Bool
abbrev Family (X : Type) := Finset (X → Bool)

def dist {X : Type} (A : Finset X) (f h : X → Bool) : ℕ :=
  (A.filter fun x => f x ≠ h x).card

def Near {X : Type} [Fintype X] (H : Family X) (k : ℕ) (f : X → Bool) : Prop :=
  ∃ h ∈ H, dist univ f h ≤ k

def Far {X : Type} [Fintype X] (H : Family X) (k : ℕ) (f : X → Bool) : Prop :=
  ∀ h ∈ H, k ≤ dist univ f h

/-- A single left-to-right pass. Transitions can depend on the address. -/
structure Machine (X S : Type) where
  start : S
  step : S → X → Bool → S
  report : S → Bool

def Machine.run {X S : Type} (M : Machine X S) (l : List X) (f : X → Bool) : Bool :=
  M.report (l.foldl (fun z x => M.step z x (f x)) M.start)

def Solves {X : Type} [Fintype X] (H : Family X) (K g : ℕ) (run : (X → Bool) → Bool) : Prop :=
  ∀ f, (Near H K f → run f = true) ∧ (Far H (K+g) f → run f = false)

/-- A finite public random tape, with arbitrary nonnegative weights. -/
def Correct {X R : Type} [Fintype X] [Fintype R] (H : Family X) (K g : ℕ)
    (w : R → ℝ) (run : R → (X → Bool) → Bool) : Prop :=
  (∀ r, 0 ≤ w r) ∧ (∑ r, w r) = 1 ∧
  ∀ f, (Near H K f → 2 ≤ 3 * ∑ r, if run r f then w r else 0) ∧
    (Far H (K+g) f → 2 ≤ 3 * ∑ r, if run r f then 0 else w r)

def scale (K g : ℕ) := min K ((K / g)^2)

end
end Noise
