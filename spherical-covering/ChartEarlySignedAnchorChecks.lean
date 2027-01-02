module

public import ChartEarlySignedAnchors

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Raised

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Each reduction uses one Taylor panel, never the full trunk. -/
theorem checked : Checked := by
  constructor
  · intro i hi hu
    interval_cases i <;> decide +kernel
  · intro j hj hu
    interval_cases j <;> decide +kernel

end SphericalCovering.ChartEarly.Signed.Raised
