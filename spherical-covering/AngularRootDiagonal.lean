module

public import AngularRootCheck

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 32000000

private theorem balance : passes balanceStream Ticks.balance := by decide +kernel
private theorem price : passes priceStream Ticks.price := by decide +kernel
private theorem variation : passes partialStream Ticks.partialX := by decide +kernel

/-- The seven diagonal inequalities and both polynomial supports are
checked; only the separate off-diagonal cone inequalities are assumed. -/
theorem diagonal (hc : proposal.Cones .initial 46 6.5 0.75) : AngularInputs 46 6.5 .initial :=
  inputs_of_checks price variation balance hc

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion
