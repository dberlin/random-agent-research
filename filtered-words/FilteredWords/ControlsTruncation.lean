module

public import FilteredWords.Controls

@[expose] public section

namespace FilteredWords
namespace Controls

set_option maxRecDepth 100000 in
/-- **`check_truncation` replicated.** For each of the `9⁴ = 6561` matrices `mat ∈ (𝔽₃²)⁴`, the
truncated polynomial assembled from the `2 × 2` minors (Leibniz determinant mod 3) has a coefficient
nonzero mod 3 if and only if `rank₃(mat) = 2`. All 6561 cases pass. Proved by kernel evaluation. -/
theorem check_truncation_eq : check_truncation = some 6561 := by decide +kernel

end Controls
end FilteredWords
