module

public import ExteriorC16Coefficients
public import BernsteinCone

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.Support
open C16 Finset Real BernsteinCone

/-! A single affine slope per strip suffices in place of the adaptive
slopes in Aquila's `tails.cpp`. Express the argument of B in the Bernstein
basis. After subtracting the support plane, each Bernstein coefficient
has a nonnegative Chebyshev lower bound, constant mode minus the sum
of the magnitudes of all other modes. -/

structure Row where
  order : ℕ
  intercept : ℤ
  slope : ℤ
  rise : ℤ
  anchor : ℤ
  tilt : ℤ

/-- All five scalar entries are in thousandths. -/
def row : Strip → Row
  | .first => ⟨10,510,480,200,790,0⟩
  | .second => ⟨17,511,1640,800,873,36⟩
  | .third => ⟨32,494,3260,650,919,14⟩

def zsum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => zsum f k + f k

def coeff (s : Strip) (i j l : ℕ) :=
  Binary.scaled (literal s i j (3+2*degree s+l))

def basis (n k l : ℕ) := k.fast_choose l * l.factorial * (n-l).factorial

def contract (s : Strip) (i j k : ℕ) :=
  zsum (fun l => coeff s i j l * basis (row s).order k l) (degree s+1)

/-- The coefficient at k/N of slope × (anchor − S) − intercept,
with x² written as (1 + T₂(x))/2. Clear 2·10⁶ N. -/
def correction (r : Row) (i j k : ℕ) : ℤ :=
  let N := (r.order:ℤ)
  let z := r.anchor*N-1000*k
  if j = 0 then
    if i = 0 then 2*r.slope*z+r.rise*r.tilt*N-2000*r.intercept*N
    else if i = 1 then 2*(r.rise*z+r.slope*r.tilt*N)
    else if i = 2 then r.rise*r.tilt*N else 0
  else 0

def term (s : Strip) (i j k : ℕ) : ℤ :=
  2000000*(row s).order*contract s i j k +
    (Binary.scale:ℤ)*(row s).order.factorial*correction (row s) i j k

def debit (i j : ℕ) (z : ℤ) := if i+j = 0 then z else -|z|

/-- High mixed modes are charged once in the original monomial basis,
before taking any Bernstein coefficients. The allowed loss is 1/1000. -/
def keep : Strip → ℕ
  | .first => 5 | .second => 10 | .third => 9

def penalty (s : Strip) (i j : ℕ) :=
  if i+j < keep s then 0 else zsum (fun l => |coeff s i j l|) (degree s+1)

def loss (s : Strip) :=
  zsum (fun i => zsum (fun j => penalty s i j) (nt s)) (nr s)

def score (s : Strip) (i j k : ℕ) :=
  if i+j < keep s then debit i j (term s i j k) else 0

def check (s : Strip) (k : ℕ) :=
  zsum (fun i => zsum (fun j => score s i j k) (nt s)) (nr s)

def test (s : Strip) : Bool :=
  decide (1000*loss s ≤ (Binary.scale:ℤ)) &&
    (List.range ((row s).order+1)).all fun k => decide (0 ≤ check s k)

end SphericalCovering.AngularLoss.Exterior.Support
