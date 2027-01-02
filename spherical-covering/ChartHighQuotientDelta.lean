module

public import ChartHighQuotientChecks
public import ChartHighQuotientLocal

@[expose] public section
namespace SphericalCovering.ChartHighQuotient.First
open ChartHighFrame101 ChartGaussian.TestData ChartGaussian.Moments.Mass.Taylor

def delta (P p₀ : Model) := cap.delta 101 ChartHighSine.t K P p₀

/-- The unbalanced price row has too much variation to certify a
positive denominator on one global leaf. Keep its full error radius on
each quarter, and translate the two nominal polynomials together. -/
def priceTest (P p₀ : Model) :=
  let d := delta P p₀
  d.localTest (-3) 0.272450750685 (-100) 0.277 &&
  d.localTest (-1) 0.273277135356 (-100) 0.277 &&
  d.localTest 1 0.274049001459 (-100) 0.277 &&
  d.localTest 3 0.274765796797 (-100) 0.277

variable {order : ℕ} {path : JetBall.PricePath 101 order (43/250)} {P p₀ : Model}

theorem delta_check (hp : P.Fits ((data order path).input.price.row true))
    (hq : p₀.Fits ((data order path).input.price.row false)) (e : priceTest P p₀ = true)
    (I : Enclosure) :
    (data order path).input.delta.Checks (hull I).delta (-1) 1 := by
  have t := (fits order path).delta ChartHighSine.t_has (K_fits order path) hp hq
  simp only [priceTest,Bool.and_eq_true] at e
  refine .split (t := 0) (by norm_num) (.split (t := -1/2) (by norm_num) ?_ ?_)
    (.split (t := 1/2) (by norm_num) ?_ ?_)
  · exact t.localChecks (-3) 0.272450750685 (-100) 0.277 (by norm_num [hull])
      (by norm_num [hull]) (by norm_num) (by norm_num) e.1.1.1
  · exact t.localChecks (-1) 0.273277135356 (-100) 0.277 (by norm_num [hull])
      (by norm_num [hull]) (by norm_num) (by norm_num) e.1.1.2
  · exact t.localChecks 1 0.274049001459 (-100) 0.277 (by norm_num [hull])
      (by norm_num [hull]) (by norm_num) (by norm_num) e.1.2
  · exact t.localChecks 3 0.274765796797 (-100) 0.277 (by norm_num [hull])
      (by norm_num [hull]) (by norm_num) (by norm_num) e.2

theorem of_price (hp : P.Fits ((data order path).input.price.row true))
    (hq : p₀.Fits ((data order path).input.price.row false)) (e : priceTest P p₀ = true) :
    (data order path).input.Quotients (hull psi) :=
  quotients order path (delta_check hp hq e psi)

end SphericalCovering.ChartHighQuotient.First
