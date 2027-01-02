module

public import ExteriorSupportTable

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.Support

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem verifiedThird : test .third = true := by decide +kernel

end SphericalCovering.AngularLoss.Exterior.Support
