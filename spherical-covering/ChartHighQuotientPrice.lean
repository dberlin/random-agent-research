module

public import ChartHighQuotientDelta
public import ChartHighAnchorRows

@[expose] public section
namespace SphericalCovering.ChartHighQuotient.First
open ChartHighAnchor (model)
open ChartHighFrame101 ChartGaussian.Moments.Mass.Taylor

theorem rows_fit (path : JetBall.PricePath 101 74 (43/250)) (hp : path.starts = ChartHighAnchor.starts)
    (j : Bool) : (model j).Fits ((data 74 path).input.price.row j) := by
  change (model j).Fits (ChartQuotient.rowBall
    ((JetBall.panel 365 74 (43/250) path.starts).d j 101) 74
      (((1/500:ℚ):ℝ)/(Grid.radius 365 (43/250):ℝ)))
  rw [hp]
  exact ChartHighAnchor.model_fits j

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
theorem price_pass : priceTest (model true) (model false) = true := by
  decide +kernel

theorem quotients74 (path : JetBall.PricePath 101 74 (43/250)) (hp : path.starts = ChartHighAnchor.starts) :
    (data 74 path).input.Quotients (hull psi) :=
  of_price (rows_fit path hp true) (rows_fit path hp false) price_pass

end SphericalCovering.ChartHighQuotient.First
