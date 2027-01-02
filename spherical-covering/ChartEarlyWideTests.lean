module

public import ChartEarlyWideModels
public import ChartEarlyWidePower
public import ChartHighRegularScale
import all ChartJetWeights

@[expose] public section
namespace SphericalCovering.ChartEarly.Wide
open ChartMiddle ChartMiddle.Cost ChartMiddle.Coupled ChartHighQuotient
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartHighRegular (modelPower)
open ChartEarly.Concentration.Jet (load)

/-- Each translated panel has a different center and scale but uses the
same common anchor. The companion chamber is needed only through degree 6. -/
def centerQ (i : ℕ) := (edge i+edge (i+1)-2)/80
def slopeQ (i : ℕ) := (edge (i+1)-edge i)/80
def offset (i : ℕ) := (centerQ i-middle)/radius 365 middle
def widthQ (i : ℕ) := slopeQ i/radius 365 (centerQ i)
def windowStart (i : ℕ) := load (cp i false) (cp i true)

def transferred (i : ℕ) (j : Bool) :=
  Concentration.Jet.check 41 (JetBall.move 365 74 middle starts (offset i) j) (cp i j)

def rawModel (i m : ℕ) (j : Bool) := ChartHighAnchor.evaluate
  (JetBall.column 365 74 (centerQ i) (windowStart i j) m) (widthQ i) 74

def scaleModel (i m : ℕ) :=
  let v := JetBall.Weights.invPi
  let slope := radius 365 (centerQ i)*widthQ i
  modelPower (Model.affine ((rat ((1-centerQ i)/2)).mul v) ((rat (-slope/2)).mul v)) ((41-m)/2)

def normalized (i m : ℕ) (j : Bool) :=
  let linked := if j then (rawModel i m true).sub ((Compute.scalar m).mul (rawModel i m false))
    else rawModel i m false
  ((Compute.scalar (2^90)).mul (scaleModel i m)).mul linked

def aModel (i : ℕ) := Model.affine (rat (centerQ i)) (rat (slopeQ i))
def bank (i : ℕ) : Bank := fun m j p => (data i m j p).model

def seeds (i : ℕ) := [33,35,37,39,41].all fun m => [false,true].all fun j =>
  ChartHighRegular.accepts (normalized i m j) (bank i m j [])

def testRatio (a b : Model) (I : Box) :=
  ChartHighQuotient.check a b (rat ((I.lo+I.hi)/2)) (rat I.lo) (rat I.hi)

def ratios (i : ℕ) (j : Bool) :=
  let d := bank i 41 j []
  testRatio (Compute.E (bank i) 41 j) d (E i j) && testRatio (Compute.L (bank i) 41 j) d (L i j) &&
  (Regular.patterns 6).all fun p =>
    if p.sum = 6 ∧ p.SortedGE then testRatio (bank i 41 j p) d (cubes i j p) else true

def within (i : ℕ) (p : Pattern) (I : Box) :=
  let d := bank i 41 false p
  decide (0 < I.lo ∧ 0 < I.hi) && le (rat (I.lo*(scaleLimits i).2)) d.lower &&
    le d.upper (rat (I.hi*(scaleLimits i).1))

def amounts (i : ℕ) := within i [] (den i) &&
  (Regular.patterns 8).all fun p => if p.sum = 8 ∧ p.SortedGE then within i p (zero i p) else true

structure Accepted (i : ℕ) : Prop where
  moved : ∀ j, transferred i j = true
  bases : seeds i = true
  regular : Compute.accepts 41 (bank i) (aModel i) = true
  normal : ∀ t < 8, Sharp.Ordinary.testRow (bank i) (aModel i) t = true
  quotes : ∀ j, ratios i j = true
  raw : amounts i = true

end SphericalCovering.ChartEarly.Wide
