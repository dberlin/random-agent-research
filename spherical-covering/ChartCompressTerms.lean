module

public import ChartCompressCoefficient

@[expose] public section
namespace SphericalCovering.ChartMiddle.Cost.Compress
open ChartGaussian.Envelope

def termCheck {k : ℕ} (t : Table k) := t.all fun a => decide (terms a.1 = a.2.2)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem check3 : termCheck t3 = true := by decide +kernel

theorem check4 : termCheck t4 = true := by decide +kernel

end SphericalCovering.ChartMiddle.Cost.Compress
