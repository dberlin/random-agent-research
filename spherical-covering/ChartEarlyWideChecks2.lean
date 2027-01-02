module

public import ChartEarlyWideTests

@[expose] public section
namespace SphericalCovering.ChartEarly.Wide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem checks2 : Accepted 2 := by
  constructor
  · intro j; cases j <;> decide +kernel
  · apply List.all_eq_true.mpr
    intro m hm
    simp at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · apply List.all_eq_true.mpr
    intro t ht
    have := List.mem_range.mp ht
    interval_cases t <;> decide +kernel
  · intro t ht; interval_cases t <;> decide +kernel
  · intro j; cases j <;> decide +kernel
  · decide +kernel

end SphericalCovering.ChartEarly.Wide
