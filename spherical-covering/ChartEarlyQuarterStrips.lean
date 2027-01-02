module

public import ChartEarlyRadiusPanel
public import ChartEarlySignedWideMesh

@[expose] public section
namespace SphericalCovering.ChartEarly.Quarter

/-- The next coefficient group pays for all the preceding norm strips,
including the shared interval in the displaced mean. -/
theorem strips : Signed.Family.mesh.all (fun w => RadiusPanel.quarter.ok w.x w.R) = true := by
  decide +kernel

end SphericalCovering.ChartEarly.Quarter
