module

public import FilteredWords.Controls

@[expose] public section

namespace FilteredWords
namespace Controls

set_option maxRecDepth 100000 in
/-- **`check_program` replicated.** For all 256 pairs of independent child draws (16 × 16, each of
probability `1/16`), the shared-product rows have positive total mass, and after accumulation the exact
first moment of every word `(x,y)`, `x,y < 4`, is `1` if `x ≢ y (mod 2)` and `0` otherwise, every second
moment is at most `64` times the first moment, and the total second moment exceeds `64`. The check
returns `(256, 8, 1383589/18432)`, as printed by the script. Proved by kernel evaluation. -/
theorem check_program_eq : check_program = some (256, 8, 1383589 / 18432) := by decide +kernel

end Controls
end FilteredWords
