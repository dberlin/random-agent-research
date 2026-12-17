module
public import NarrowBase

@[expose] public section
noncomputable section
namespace LeastPrimeBitBounds.Narrow
open Finset Real GrowingBudget SieveModel
open scoped Classical

/-- The high penalty makes the negative term disappear unless exactly one
high prime hits, and that prime belongs to the negative set. -/
def high (m r : ℕ) (X Q H : Finset ℕ) (c : ℝ) (n : ℕ) :=
  (c / harmonic X * light X n - 1 / harmonic Q * light Q n *
    (2 - light Q n - light X n - light H n)) * wgt m r H n

def signal (m r : ℕ) (X Q H L : Finset ℕ) (c : ℝ) (x : ℕ) :=
  high m r X Q H c (4*x+1) * wgt m r L (4*x+1)

def extra (m r : ℕ) (Q H L : Finset ℕ) (x : Input m) :=
  light Q (number x) * (light L (number x) * wgt m r L (number x)) * wgt m r H (number x)

structure Layers (m d e r : ℕ) (X Q H L : Finset ℕ) : Prop where
  hl : 10^20 ≤ log m
  he : 1000*log m ≤ e
  ed : 2*e ≤ d
  rd : 100*d ≤ r
  rm : r ≤ m
  dx : dyadic d X
  dq : dyadic d Q
  dj : Disjoint X Q
  xp : 0 < harmonic X
  qp : 0 < harmonic Q
  eqL : L = primes e
  eqH : H = (primes d \ (X ∪ Q)) \ L

end LeastPrimeBitBounds.Narrow
