module

public import Thm6B_Exists
public import Thm6S_Exists
public import Thm6_Cost
public import Thm6_Numerics

/-!
# Theorem 6 (depth-six description obstruction)

Assembly of the five parts of `Theorem6` (statement in `Theorem6Statement.lean`):
the main existence statement from `Thm6.baseExists` (the random linear layers) and
`Thm6.selExists` (the random choice of products) through the reduction chain
`star_of_sel`, `products_of_star`, `core_of`, `main_of_core`; and the side statements
`theorem6Regime`, `theorem6Cost`, `theorem6Budget`, `theorem6Scope`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

/-- **Theorem 6.** -/
theorem theorem6 : Theorem6 :=
  ⟨Thm6.main_of_core (Thm6.core_of Thm6.baseExists
      (Thm6.products_of_star (Thm6.star_of_sel Thm6.selExists))),
    theorem6Regime, theorem6Cost, theorem6Budget, theorem6Scope⟩

end SelectiveLookup
