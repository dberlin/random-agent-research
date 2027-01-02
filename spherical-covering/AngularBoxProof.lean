module

public import AngularMiddleProof.Checked

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks

theorem all_checked (b : Box) : tables.Checked b := by
  cases b
  · exact far_checked
  · exact near_checked
  · exact positive_checked

end SphericalCovering.AngularLoss.AngularRoot.Cell.MiddleTicks
