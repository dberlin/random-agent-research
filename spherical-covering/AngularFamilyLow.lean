module

public import AngularFamilyReplay

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46

set_option maxRecDepth 18000 in
set_option maxHeartbeats 60000000 in
theorem first_eight : Replay.Covers 0 8 :=
  Replay.sound (b := 640) (start := 0) (count := 8) (by decide +kernel)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
