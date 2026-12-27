module

public import Thm12_Main
public import Thm12_Budget
public import Thm12_Converse
public import Thm12_PowerRange
public import Thm12_NoProbe

set_option autoImplicit false
@[expose] public section

namespace SelectiveLookup

/-- Theorem 12: uniform separation, the agreement-list price, and the fixed-scale regime. -/
theorem theorem12 : Theorem12 :=
  ⟨Thm12.main_of_core Thm12.coreExistence, theorem12Cost, theorem12Budget, theorem12Regime⟩

#print axioms theorem12
#print axioms theorem12Converse
#print axioms theorem12ConverseUpper
#print axioms Thm12.power_range
#print axioms Thm12.quadratic_no_probe

end SelectiveLookup
