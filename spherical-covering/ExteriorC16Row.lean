module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Arithmetic

/-- Increasing powers of the diagonal parameter T, with integer coefficients. -/
def power {R : Type} [CommRing R] (t : R) : List ℤ → R
  | [] => 0
  | a :: p => a + t * power t p

/-- A signed polynomial for mode `(i,j)` of the projective parameter basis. -/
structure Row where
  i : ℕ
  j : ℕ
  coeff : List ℤ

noncomputable def field (u v : ℕ → ℝ) (rows : List Row) (t : ℝ) :=
  (rows.map fun r => u r.i * v r.j * power t r.coeff).sum

noncomputable def denom (u v : ℕ → ℝ) (rows : List Row) (D : ℕ → ℕ → ℤ) :=
  (rows.map fun r => u r.i * v r.j * (D r.i r.j : ℝ)).sum

end SphericalCovering.AngularLoss.Exterior.C16.Arithmetic
