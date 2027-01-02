module

public import ChartHighRows101
public import ChartHighRegular

@[expose] public section
namespace SphericalCovering.ChartHighRows
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall

theorem checked (h : Chain 101 (panel 365 74 (43/250) ChartHighAnchor.starts)) :
    ChartPartition.Checked 101 18 18.4 :=
  checked_of_inputs h (ChartHighRegular.inputs h)

end SphericalCovering.ChartHighRows
