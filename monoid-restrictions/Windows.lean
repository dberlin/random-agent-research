module

public import Measurements
public import Spans
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset Separators Components

/-- Child indices of the two pinned flanks, inclusive. -/
structure Window (I : Type) where
  site : I
  lo : ℕ
  hi : ℕ

variable {I M : Type}

/-- `hit i p` records an occurrence of the selected site i in child p.
The first and last occupied children are adjacent to the flanks. -/
structure Layout (R : ℕ) (hit : I → ℕ → Prop) (l : List (Window I)) : Prop where
  sorted : l.Pairwise (fun z w => z.hi < w.lo)
  distinct : (l.map Window.site).Nodup
  bounds : ∀ z ∈ l, z.lo + 1 < z.hi ∧ z.hi < R
  ends : ∀ z ∈ l, hit z.site (z.lo + 1) ∧ hit z.site (z.hi - 1)
  covers : ∀ i p, hit i p → ∃ z ∈ l, z.site = i ∧ z.lo < p ∧ p < z.hi

variable [Monoid M]

/-- Product of actual child values in the half-open interval [a,b). -/
def piece (w : Finset I → ℕ → M) (B : Finset I) (a b : ℕ) :=
  ((List.range' a (b-a)).map (w B)).prod

/-- Nonselected positions are already pinned. Repeated reads are allowed. -/
def Local (R : ℕ) (hit : I → ℕ → Prop) (w : Finset I → ℕ → M) : Prop :=
  ∀ p < R, ∀ B C : Finset I, (∀ i, hit i p → (i ∈ B ↔ i ∈ C)) → w B p = w C p

variable [Fintype M] [DecidableEq M]

/-- The only rank hypotheses are tests of the two neighbours, at the
baseline and after changing the owner everywhere. -/
def Tests (R : ℕ) (hit : I → ℕ → Prop) (w : Finset I → ℕ → M) : Prop :=
  ∀ i p, hit i p → ∀ q, q+1 = p ∨ q = p+1 → ∀ B : Finset I, B = ∅ ∨ B = {i} →
    rank (w B q) = rank (piece w B 0 R)

end MonoidRestrictions.Physical
