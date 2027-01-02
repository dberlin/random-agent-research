module

public import ChartEarlySignedQuarterAnchors
public import ChartEarlySignedPackPower

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Quarter

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

theorem verified : pack.Verified := by
  refine ⟨anchors_valid,?_,?_⟩
  · intro j hj hu; interval_cases j <;> decide +kernel
  · intro j hj hu; interval_cases j <;> decide +kernel

end SphericalCovering.ChartEarly.Signed.Quarter
