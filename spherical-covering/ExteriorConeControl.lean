module

public import ExteriorConeCells
public import ExteriorConeBernstein
public import ExteriorConeElevation

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Real Set BernsteinCone
open scoped Classical

/-- All entries are unshifted. The two value rows are indexed by 0 through
D, their differences by 0 through D−1. -/
structure Box where
  L : ℚ
  h : ℕ → ℚ
  H : ℕ → ℚ
  c : ℕ → ℚ
  C : ℕ → ℚ
  b : ℕ → ℚ
  B : ℕ → ℚ
  dh : ℕ → ℚ
  dc : ℕ → ℚ
  DC : ℕ → ℚ

structure Witness where
  L : ℚ
  Bm : ℚ
  Bp : ℚ
  Cm : ℚ
  Cp : ℚ
  Cd : ℚ
  d : ℚ

def dhShift : Strip → ℚ | .first => 4/10^7 | _ => 5/10^7
def dcShift : Strip → ℚ | .first => 1/10^6 | _ => 12/10^7

def Box.hLo (b : Box) (s : Strip) (i : ℕ) := b.h i - dhShift s
def Box.hHi (b : Box) (s : Strip) (i : ℕ) := b.H i + dhShift s
def Box.cLo (b : Box) (s : Strip) (i : ℕ) := b.c i - dcShift s
def Box.cHi (b : Box) (s : Strip) (i : ℕ) := b.C i + dcShift s
def Box.vLo (b : Box) (s : Strip) (i : ℕ) := b.cLo s i - 1/10^5

def Box.tilt (b : Box) (s : Strip) (k i : ℕ) :=
  min 0 (min (lowerA s k*b.vLo s i) (upperA s k*b.vLo s i) - b.hHi s i)

noncomputable section

/-- Control bounds for the corrected field and its two derivatives. -/
structure Realizes (s : Strip) (n : ℕ) (K : ℝ) (φ : Fields) (b : Box) where
  H : ℕ → ℝ
  C : ℕ → ℝ
  B : ℕ → ℝ
  price : (b.L:ℝ)/3 ≤ centerPrice s n K
  hexact : ∀ u (hu : u ∈ Icc (0:ℝ) 1), φ.H u = (bernstein (degree s) u hu.1 hu.2).mean (fun i => H i.val)
  cexact : ∀ u (hu : u ∈ Icc (0:ℝ) 1), φ.C u = (bernstein (degree s) u hu.1 hu.2).mean (fun i => C i.val)
  bexact : ∀ u (hu : u ∈ Icc (0:ℝ) 1), φ.b u = (bernstein (degree s) u hu.1 hu.2).mean (fun i => B i.val)
  h : ∀ i ≤ degree s, H i ∈ Icc (b.hLo s i : ℝ) (b.hHi s i : ℝ)
  c : ∀ i ≤ degree s, C i ∈ Icc (b.cLo s i : ℝ) (b.cHi s i : ℝ)
  bnd : ∀ i ≤ degree s, B i ∈ Icc (b.b i : ℝ) (b.B i : ℝ)
  dh : ∀ i < degree s, (b.dh i : ℝ) ≤ (degree s:ℝ)*(H (i+1)-H i)
  dc : ∀ i < degree s, (degree s:ℝ)*(C (i+1)-C i) ∈ Icc (b.dc i : ℝ) (b.DC i : ℝ)
  hd : Differentiable ℝ φ.H
  cd : Differentiable ℝ φ.C

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
