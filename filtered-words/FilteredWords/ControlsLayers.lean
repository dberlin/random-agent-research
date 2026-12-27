module

public import FilteredWords.Controls

@[expose] public section

namespace FilteredWords
namespace Controls

set_option maxRecDepth 100000 in
/-- **`check_layers` replicated.** For each `k ∈ {1,2,4}` and each of the 27 test vectors `u ∈ 𝔽₃³`,
the weighted `bins3` buckets of the 81 records satisfy every assert of the script: per bucket of size
`> 1`, `max(a)·k ≤ mass`; the unbiased estimate equals the exact `mass`; and the variance bound
`var·k ≤ mass²` holds. All 81 cases pass. Proved by kernel evaluation. -/
theorem check_layers_eq : check_layers = some 81 := by decide +kernel

end Controls
end FilteredWords
