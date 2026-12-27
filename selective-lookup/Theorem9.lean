module

public import Thm9_ExactBounds

/-!
# Theorem 9: charging feedback

The correlation estimate and exact forward cost in the balanced regime, together with
the unrestricted full-probing and zero-forward-bit endpoints.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice

open scoped BigOperators Classical

/-- The supremum in the definition of the optimal correlation is a maximum.
Even with arbitrary interleavings there are only finitely many output functions. -/
theorem Cstar9_mem (b B t r q : ℕ) : Cstar9 b B t r q ∈ achievable9 b B t r q := by
  let score (f : Table b → Tuple b B → Bool) : ℝ :=
    |𝔼 g, 𝔼 x, tableSign (f g x) * lookupSign g x|
  apply (achievable9_nonempty b B t r q).csSup_mem
  refine (Set.finite_range score).subset ?_
  rintro c ⟨T, enc, dec, _, rfl⟩
  exact ⟨fun g x => runProto (bits x) (dec g) (enc x), rfl⟩

/-- **Theorem 9.** -/
theorem theorem9 : Theorem9 :=
  ⟨theorem9_bounds, theorem9_exactCost, theorem9_fullProbes, theorem9_noForward⟩

#print axioms Cstar9_mem
#print axioms theorem9_bounds
#print axioms theorem9_exactCost
#print axioms theorem9_fullProbes
#print axioms theorem9_noForward
#print axioms theorem9

end SelectiveLookup.ReadPrice
