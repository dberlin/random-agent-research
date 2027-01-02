module

public import ChartEarlySignedQuarterData

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Quarter

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem anchors_valid (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 19) : pack.check j = true := by
  interval_cases j <;> decide +kernel

end SphericalCovering.ChartEarly.Signed.Quarter
