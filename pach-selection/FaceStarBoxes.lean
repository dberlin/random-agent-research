module

public import FaceCornerCheck

@[expose] public section
namespace PachSelection.Orthant.Star
open Disphenoid Disphenoid.Band

/-- Ranges for `M`, `w`, and the three orthant gradient coordinates. -/
structure Box where
  m : Band
  w : Band
  a : Band
  b : Band
  c : Band

def rad (m w : Band) := (pt 1-m)/((pt 1+m)*(pt 1-w.sqr))
def tilt (m w : Band) := w*(rad m w).root
def last (m w : Band) := (m-w.sqr)/(pt 1-w.sqr)

def bounds (m w : Band) : Box :=
  ⟨m,w,(-(tilt m w)).acos,(tilt m w).acos,(last m w).acos⟩

def chartCheck (m w : Band) := decide (0 < (pt 1-w.sqr).lo ∧ 0 < ((pt 1+m)*(pt 1-w.sqr)).lo) &&
  (rad m w).rootCheck && (-(tilt m w)).arcCheck && (tilt m w).arcCheck && (last m w).arcCheck

namespace Box
variable (D : Box)

def den₁ := pt 2*(pt 1-D.m)
def den₂ := pt 2*(pt 1+D.m)
def den₃ := pt 1-pt 2*D.w.sqr/(pt 1+D.m)

def regular := decide (0 < D.den₁.lo ∧ 0 < D.den₂.lo ∧ 0 < (pt 1+D.m).lo ∧ 0 < D.den₃.lo ∧
  0 < D.a.lo ∧ 0 < D.b.lo ∧ 0 < D.c.lo)

def variance (x y z : Band) : ℚ :=
  ((x+y).sqr/D.den₁+(x-y).sqr/D.den₂+(z+D.w*(x-y)/(pt 1+D.m)).sqr/D.den₃).hi

def cap (r : ℚ) : ℚ :=
  if 0 < D.m.lo then min 1 (max 0 ((0.1575+5.4*min 0.04 (D.m.hi/6.16)-r)/D.m.lo-1)) else 1

def corner (f : Band → Band → ℚ) (v : ℚ) : ℚ :=
  max (max (f (pt 1) (pt 0)) (f (pt 0) (pt 1))) (max (f (pt 1) (pt v)) (f (pt v) (pt 1)))

def q₁ := corner (fun y z => D.variance (-(D.b*y+D.c*z)/D.a) y z) (D.cap (-D.w.hi))
def q₂ := corner (fun x z => D.variance x (-(D.a*x+D.c*z)/D.b) z) (D.cap D.w.lo)
def q₃ := corner (fun x y => D.variance x y (-(D.a*x+D.b*y)/D.c)) (D.cap D.m.lo)

def top := max D.q₁ (max D.q₂ D.q₃)

def score (q : ℚ) := D.m.hi^2*q

def gap (k : ℚ) := 1+D.m.lo^2/6+3*D.m.lo^4/40-0.017*(3.1416-2*D.m.lo)*D.m.hi^2*k^3

def test :=
  let q := D.top
  let k := lowerRoot (q/(1-D.score q))+0.000001
  D.regular && decide (0 ≤ D.m.lo ∧ D.m.hi ≤ 0.374 ∧ 0 ≤ q ∧ D.score q < 0.465 ∧
    0 ≤ k ∧ q ≤ k^2*(1-D.score q) ∧
    (6/6.16-1.6*min D.m.lo 0.2464/6.16^2 < D.gap k ∨
      0 < D.m.lo ∧ (6*0.04-1.6*0.04^2)/D.m.lo < D.gap k))

end Box

def tile (i j : ℕ) :=
  let m := pt 0.374*bin i 100
  let w := m*bin j 16
  chartCheck m w && (bounds m w).test

end PachSelection.Orthant.Star
