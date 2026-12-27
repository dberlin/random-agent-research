module

public import Thm8_Regime
public import Thm8_Exact
public import Thm8_Tree

/-!
# Theorem 8

Paper, "Theorem 8". The three assertions: the two-sided estimate
`log C_*(t,r) = -max(0, a log b - r)/2 + O(B)` in the regime `c₀ M/b ≤ B ≤ C₀ M/b`,
the exact count of messages needed at zero probes, and the parity table forcing every
address bit to be read at zero message bits.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

/-- **Theorem 8.** -/
theorem theorem8 : Theorem8 :=
  ⟨theorem8_bounds, theorem8_exactMessages, theorem8_parityTable⟩

end ReadPrice

end SelectiveLookup
