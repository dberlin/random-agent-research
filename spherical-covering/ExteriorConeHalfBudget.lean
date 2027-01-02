module

public import ExteriorConeSwept
public import ExteriorConeHalfError
public import ExteriorConeSeedEnvelope
public import ExteriorConeContraction

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
open Slab SignedControl SignedOutputs Restriction

/-- A single upstream allowance per strip, before both sweep errors and
restriction errors. The auxiliary channel is tighter on the first two strips. -/
def auxFee : Strip → ℚ
  | .third => 0.001
  | _ => 0.00031

def massFee (side : Bool) : ℚ := if side then 0.0000001 else 0.0001

structure Fees where
  A : ℚ
  J : ℚ
  V : ℚ
  W : ℚ
  D : ℚ

def auxSweep : Strip → ℚ
  | .third => 0.0001
  | _ => 0.00001

structure SweepLimit (s : Strip) (b : SweepTables) : Prop where
  A : b.priceA s ≤ 0.0001
  J : b.priceJ s ≤ auxSweep s
  D : b.priceD s ≤ 0.0000001

structure Budget (s : Strip) (side : Bool) (f : Fees) (e : Errors) : Prop where
  A : f.A + 0.0001 + 0.0013 + daSharp s + 0.0021 ≤ (e.A:ℚ)/2^49
  J : f.J + auxSweep s + auxFee s + djSharp s (f.D+0.0000001+0.000001) + 0.0021 ≤ (e.J:ℚ)/2^49
  V : f.V + 0.0000001 + 0.0001 ≤ (e.V:ℚ)/2^49
  W : f.W + massFee side + 0.0001 ≤ (e.W:ℚ)/2^49

variable {dR dt dT dx : ℕ}

structure Restricted (s : Strip) (side : Bool) (b : SweepTables) (m : Matrix)
    (head : Net dR dt dT dx) (f : Fees) : Prop where
  matrix : Restriction.check s side m = true
  radius : dR ≤ 9
  argument : dx ≤ 31
  A : Slab.cost m b.A (headBand head SignedControl.Control.A) ≤ f.A
  J : Slab.cost m b.J (headBand head SignedControl.Control.J) ≤ f.J
  V : Slab.cost m b.V (headBand head SignedControl.Control.V) ≤ f.V
  W : Slab.cost m (if side then b.M else b.W) (headBand head SignedControl.Control.W) ≤ f.W
  D : Slab.cost m b.D 0 ≤ f.D

noncomputable section

/-- Errors measured on the decoded source, before backward sweeping. The
negative half uses a cleared mass combination, the positive half just M. -/
structure SourceError (s : Strip) (side : Bool) (z : Values) (R τ T x : ℝ)
    (U C Y M N LG : ℝ → ℝ) : Prop where
  A : let a := (R-1/R)*T/(1-τ)
      |diffAt a (diffAt a (poly z.U)) x - diffAt a (poly z.Column) x -
        (diffAt a (diffAt a U) x - diffAt a C x)| ≤ 0.0013
  J : let a := (R-1/R)*T/(1-τ)
      |diffAt a (poly z.Auxiliary) x + s.b.theta*poly z.Column x -
        (diffAt a Y x + s.b.theta*C x)| ≤ (auxFee s:ℝ)
  V : |poly z.V x - R*N x| ≤ 0.0000001
  W : let d := R*((R^2-1)/(1-τ)-R*x*(R*N x))
      |poly (if side then z.M else z.W) x -
        (if side then M x else M x + s.b.ap*(LG x - 1.01*M x + s.b.beta*d))| ≤ (massFee side:ℝ)
  D : let a := (R-1/R)*T/(1-τ)
      |diffAt a (poly z.M) x - diffAt a M x| ≤ 0.000001

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
