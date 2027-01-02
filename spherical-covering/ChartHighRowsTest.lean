module

public import ChartHighRowsMoment
public import ChartHighRowsQuartic

@[expose] public section
namespace SphericalCovering.ChartHighRows
open ChartMiddle ChartMiddle.Cost

/-- `Y` majorizes the right endpoint. The positive lower bound `z` for
the damped root allows both radius conditions to use rational arithmetic. -/
structure Prices where
  z : ℚ
  R : ℚ
  Y : ℚ
  Z : ℚ

def Prices.data (p : Prices) := row p.R p.Y p.Z 1259335224002

def beta (j : ℕ) (Y : ℚ) : ℚ :=
  2-Y^2/101-rt*(113/1000)+1038/1000*(99*((j:ℚ)/80)^2)-241/1000*Y

def radiusOK (j : ℕ) (p : Prices) : Bool :=
  decide (0 < p.z ∧ p.z^2+2*(739/1000)*p.z ≤ beta j p.Y ∧
    181/100/p.z+49/1000*p.Y/p.z^2 ≤ p.R)

def pass (j : ℕ) (p : Prices) : Bool :=
  radiusOK j p && Cost.valid 101 18 80 j ticks p.data

/-- These estimates only propose prices. The kernel rechecks both squares,
the radial power and the signed budget, independently of rounding. -/
def floorRoot (a : ℚ) : ℚ := (Nat.sqrt (a.num.natAbs*10^16/a.den) : ℚ)/10^8

def propose (j : ℕ) : Prices :=
  let Y := 995/100*((j:ℚ)+1)/80
  let z := floorRoot (beta j Y + (739/1000)^2) - 739/1000
  let R := 181/100/z + 49/1000*Y/z^2
  let m := min R ((101-18+101/2000)/100)
  ⟨z,R,Y,floorRoot ((1-4/101)*R^2+m^2) + 1/10^8⟩

end SphericalCovering.ChartHighRows
