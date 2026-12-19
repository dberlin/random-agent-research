module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace CutTail
open Finset
abbrev Point := ℝ × ℝ
variable {V : Type} [DecidableEq V]

def price (a r : V → ℝ) (p : Point) (i : V) := a i * (p.1 + r i * p.2)

def Wins (F : Finset V → ℝ) (a r : V → ℝ) (S : Finset V) (p : Point) : Prop :=
  ∀ T : Finset V, T ≠ S → F S - ∑ i ∈ S, price a r p i < F T - ∑ i ∈ T, price a r p i

def Submod (F : Finset V → ℝ) : Prop :=
  ∀ S T, F (S ∪ T) + F (S ∩ T) ≤ F S + F T

def marginal (F : Finset V → ℝ) (i : V) (S : Finset V) := F (insert i S) - F S

def Bracket (r : V → ℝ) (S T : Finset V) : Prop :=
  ∃ i ∈ S \ T, ∃ j ∈ T \ S, (S \ T).erase i ≠ ∅ ∧
    ∀ k ∈ S \ T, r i ≤ r k ∧ r k ≤ r j

variable [Fintype V]

def fixed (w : V → V → ℕ) (c : V → ℝ) (S : Finset V) : ℝ :=
  (∑ i ∈ S, c i) + ∑ i ∈ S, ∑ j ∈ univ \ S, (w i j : ℝ)

def heavy (w : V → V → ℕ) (b : ℕ) (i : V) :=
  univ.filter fun j => 2^b ≤ w i j ∨ 2^b ≤ w j i
end CutTail
