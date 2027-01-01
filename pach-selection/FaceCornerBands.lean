module

public import FaceCornerRates

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

structure Cell where
  X : Band
  Y : Band
  x : Band
  y : Band
  H : Band
  Z : Band
  U : Band
  Z' : Band
  U' : Band

def evalCell (s v : Band) : Cell :=
  let X := pt 1+pt 5.16*v
  let Y := pt 1-pt (5.16*1.735)*v
  let x := s*X
  let y := s*Y
  let H := pt 1-y-pt 2*x.sqr
  let Z := x*(pt 1+y)/H
  let U := y+pt 2*x*Z
  let Z' := (X*(pt 1+y)+x*Y+Z*(Y+pt 4*x*X))/H
  let U' := Y+pt 2*(X*Z+x*Z')
  ⟨X,Y,x,y,H,Z,U,Z',U'⟩

def checkChart (c : Cell) := decide (0 < c.H.lo) && rateCheck c.x c.Z && rateCheck c.y c.U

def chartBand (c : Cell) := pt 2*rateRange c.x c.Z - pt 1.735*rateRange c.y c.U

def checkSlope (c : Cell) := decide (0 < c.H.lo) && slopeCheck c.x c.Z && slopeCheck c.y c.U

def slopeBand (c : Cell) := pt 2*slopeRange c.x c.X c.Z c.Z' - pt 1.735*slopeRange c.y c.Y c.U c.U'

variable {a b : Band} {s v : ℝ}

lemma constants : (pt 1).Holds 1 ∧ (pt 2).Holds 2 ∧ (pt 4).Holds 4 ∧ (pt 1.735).Holds 1.735 ∧
    (pt 5.16).Holds 5.16 ∧ (pt (5.16*1.735)).Holds (5.16*1.735) := by
  norm_num [pt,Holds]

lemma cell_sound (hs : a.Holds s) (hv : b.Holds v) (hc : 0 < (evalCell a b).H.lo) :
    let c := evalCell a b
    let X := 1+5.16*v
    let Y := 1-5.16*1.735*v
    let x := s*X
    let y := s*Y
    let H := 1-y-2*x^2
    let Z := x*(1+y)/H
    let U := y+2*x*Z
    let Z' := (X*(1+y)+x*Y+Z*(Y+4*x*X))/H
    let U' := Y+2*(X*Z+x*Z')
    c.X.Holds X ∧ c.Y.Holds Y ∧ c.x.Holds x ∧ c.y.Holds y ∧ c.Z.Holds Z ∧ c.U.Holds U ∧
      c.Z'.Holds Z' ∧ c.U'.Holds U' := by
  obtain ⟨h₁,h₂,h₄,_,hx,hy⟩ := constants
  have hX := h₁.add (hx.mul hv)
  have hY := h₁.sub (hy.mul hv)
  have hu := hs.mul hX
  have hw := hs.mul hY
  have hH := (h₁.sub hw).sub (h₂.mul hu.sq)
  have hZ := (hu.mul (h₁.add hw)).div hH hc
  have hU := hw.add ((h₂.mul hu).mul hZ)
  have hz := (((hX.mul (h₁.add hw)).add (hu.mul hY)).add
    (hZ.mul (hY.add ((h₄.mul hu).mul hX)))).div hH hc
  have he := hY.add (h₂.mul ((hX.mul hZ).add (hu.mul hz)))
  exact ⟨hX,hY,hu,hw,hZ,hU,hz,he⟩

lemma chart_sound (hs : a.Holds s) (hv : b.Holds v) (hc : checkChart (evalCell a b) = true) :
    (chartBand (evalCell a b)).Holds (chart s v) := by
  simp only [checkChart,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨_,_,hx,hy,hZ,hU,_,_⟩ := cell_sound hs hv hc.1.1
  have h₁ := hx.rate hZ hc.1.2
  have h₂ := hy.rate hU hc.2
  have he := (constants.2.1.mul h₁).sub (constants.2.2.2.1.mul h₂)
  unfold chart
  dsimp only
  simpa only [coRate,mul_div_assoc,chartBand] using he

lemma slope_sound (hs : a.Holds s) (hv : b.Holds v) (hc : checkSlope (evalCell a b) = true) :
    (slopeBand (evalCell a b)).Holds (slope s v) := by
  simp only [checkSlope,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hX,hY,hx,hy,hZ,hU,hz,hu⟩ := cell_sound hs hv hc.1.1
  have h₁ := hx.slope hX hZ hz hc.1.2
  have h₂ := hy.slope hY hU hu hc.2
  exact (constants.2.1.mul h₁).sub (constants.2.2.2.1.mul h₂)

end PachSelection.Orthant.Disphenoid.Band
