module

public import Theorem2Statement
public import Thm2_Depth4
public import Thm2_Linear
public import Thm2_Depth5Main

/-!
# Theorem 2 (two groups: depths four and five)

The three assertions of Theorem 2 of the paper, with the same absolute
constant `τ = 1 / 16` in the hypothesis `L ≤ τ M`.
-/

@[expose] public section

namespace SelectiveLookup

/-- **Theorem 2.** -/
theorem theorem2 : Theorem2 :=
  ⟨1 / 16, by norm_num, theorem2_depth4_at, theorem2_depth5_at, theorem2_linear_at⟩

end SelectiveLookup
