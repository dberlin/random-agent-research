module

public import ChartHighQuotientCap
public import ChartHighQuotientSeries
public import ChartHighFrame101
public import ChartHighSine

@[expose] public section
namespace SphericalCovering.ChartHighQuotient
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.TestData ChartQuotient

variable {a : Pair} {r : Ratio} {I : Enclosure}

def Pair.check (a : Pair) (q l u : ℚ) := ChartHighQuotient.check a.num a.den (rat q) (rat l) (rat u)

theorem Pair.Fits.checks (h : a.Fits r) (q l u : ℚ) (hl : (l:ℝ) = I.lo) (hu : (u:ℝ) = I.hi)
    (e : a.check q l u = true) : r.Checks I (-1) 1 :=
  ChartHighQuotient.checks h.num h.den (rat_at q) (hl ▸ rat_at l) (hu ▸ rat_at u) e

namespace First
open ChartHighFrame101
open JetBall (PricePath)

def c : ℚ := 396873523682489548/1000000000000000000
def v : ℚ := 2535512081669251/1000000000000000000

def h (m : ℕ) := lift (ChartFixed.mean m 1000000000000000000 396873523682489548)

set_option maxRecDepth 20000 in
theorem site : ChartFixed.valid 101 1000000000000000000 396873523682489548 = true := by
  decide +kernel

lemma h_at : (h 100).Has (ChartConcentration.exitH 100 c) ∧
    (h 101).Has (ChartConcentration.exitH 101 c) := by
  have e : (c:ℝ) = (↑(396873523682489548:ℤ):ℝ)/(↑(1000000000000000000:ℕ):ℝ) := by norm_num [c]
  rw [e]
  have hi := (ChartFixed.site site).1.inside
  exact ⟨lift_at ((ChartFixed.pair site).1.mean hi),lift_at ((ChartFixed.pair site).2.mean hi)⟩

def cap : Cap :=
  ⟨numerator 100 c v (h 100),denominator 100 c v (h 100),
   numerator 101 c v (h 101),denominator 101 c v (h 101),
   Model.affine (rat c) (rat v),Model.scalar (rat (100/101)),Model.scalar (rat (1/101))⟩

variable (order : ℕ) (path : PricePath 101 order (43/250))

theorem fits : cap.Fits (data order path).input := by
  have hc : (data order path).input.c = (c:ℝ) := by norm_num [data,JetBall.CellData.input,c]
  have hv : (data order path).input.v = (v:ℝ) := by norm_num [data,JetBall.CellData.input,v]
  constructor
  · rw [Input.a,hc,hv]; exact numerator_at v h_at.1
  · rw [Input.b,hc,hv]; exact denominator_at v h_at.1
  · rw [Input.F,hc,hv]; exact numerator_at v h_at.2
  · rw [Input.G,hc,hv]; exact denominator_at v h_at.2
  · rw [Input.ref,hc,hv]; exact Model.affine_at (rat_at c) (rat_at v)
  · rw [show ((↑(101:ℕ):ℝ)-1)/↑(101:ℕ) = (↑(100/101:ℚ):ℝ) by norm_num]
    exact Model.scalar_at (rat_at _)
  · rw [show 1/(↑(101:ℕ):ℝ) = (↑(1/101:ℚ):ℝ) by norm_num]
    exact Model.scalar_at (rat_at _)

theorem psi_fits : (cap.psi ChartHighSine.t).Fits (data order path).input.psi :=
  (fits order path).psi ChartHighSine.t_has

def K := Model.affine (rat (91/5)) (rat (1/5))

theorem K_fits : K.Fits (data order path).input.K := by
  rw [Input.K,show (data order path).input.k = (↑(91/5:ℚ):ℝ) by
    norm_num [data,JetBall.CellData.input,JetBall.midK],
    show (data order path).input.w = (↑(1/5:ℚ):ℝ) by
      norm_num [data,JetBall.CellData.input,JetBall.widthK]]
  exact Model.affine_at (rat_at _) (rat_at _)

end First
end SphericalCovering.ChartHighQuotient
