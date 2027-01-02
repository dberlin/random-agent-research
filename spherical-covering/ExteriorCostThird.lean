module

public import ExteriorCostFinish

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.FieldCost.Grid

set_option maxRecDepth 12000 in
set_option maxHeartbeats 32000000 in
theorem checkedThird : accept .third = true := by decide +kernel

end SphericalCovering.AngularLoss.Exterior.FieldCost.Grid
