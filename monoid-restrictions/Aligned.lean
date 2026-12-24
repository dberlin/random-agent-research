module

public import Price

@[expose] public section
namespace MonoidRestrictions.Physical
open Finset

/-- Address of the first factor in the aligned block of length D. -/
def origin (D p : ℕ) := p / D * D

variable {I M : Type} [DecidableEq I] [Fintype I] [Monoid M]

def bits (x : I → Bool) : Finset I := univ.filter fun i => x i = true

def toggle (x : I → Bool) (B : Finset I) (i : I) := if i ∈ B then !x i else x i

/-- `false` at an inactive position retains its fixed factor. -/
def rebase (owner : ℕ → I) (active : Finset ℕ) (u : ℕ → Bool → M) (x : I → Bool)
    (p : ℕ) (b : Bool) := if p ∈ active then u p (if b then !x (owner p) else x (owner p))
      else u p false

def interval (owner : ℕ → I) (active : Finset ℕ) (u : ℕ → Bool → M)
    (x : I → Bool) (a D : ℕ) := piece (siteFactor owner (· ∈ active) u) (bits x) a (a+D)

def block {N : ℕ} (owner : ℕ → I) (active : Finset ℕ) (u : ℕ → Bool → M)
    (R : ℕ) (x : I → Bool) (j : ℕ) (p : Fin N) :=
  interval owner active u x (origin (R^j) p.val) (R^j)

end MonoidRestrictions.Physical
