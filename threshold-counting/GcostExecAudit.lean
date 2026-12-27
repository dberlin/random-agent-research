module

public import GcostExecGuard

@[expose] public section

/-! Axiom audit of the GCOSTA track: the clocked twin of `ProductPanel.execute` and its
application to the substituted guard scores of Theorem 7. -/

namespace ThresholdCounting

open ProjectionGuard ProjectionGuard.GuardPanel

/-- Nonvacuity check for the oracle hypotheses of `Gcost.guard_execute_bit_cost`: a reader of
the patched Boolean table with the required value proof exists.  This is a *satisfiability*
witness only, kept as an `example` so that it cannot be used anywhere: its charge is declared
rather than performed, so it is not an honest instrumentation.  The cost theorem is honest
exactly when the supplied `cy` really computes the table -- as the explicit `t`-free answers
`Guard7Proj.ansX` of the GUARD track do. -/
example {ι D : Type} [DecidableEq D] [Fintype D] [DecidableEq ι] [Fintype ι]
    {L E : ι → D → ℝ} {θ : ι → ℚ} {e : ι → ℕ} {t : ℝ} {u : D → ℝ}
    (p : SparseProjections L E (GuardPanel.realVec θ) e (fun _ => true) t u)
    (z : Term L) (a : SparseKey E z.1.val) :
    ∃ cy : (D → Bool) → ι → Counted Bool,
      (∀ x i, (cy x i).val = patchBits p z a x i) ∧ (∀ x i, (cy x i).cost ≤ 1) :=
  ⟨fun x i => ⟨patchBits p z a x i, 1⟩, fun _ _ => rfl, fun _ _ => le_rfl⟩

#print axioms ProductPanel.CScore.cexecute_val
#print axioms ProductPanel.CScore.cexecute_cost_le
#print axioms ProductPanel.CScore.ecount_le
#print axioms ProjectionGuard.Gcost.cguard_val
#print axioms ProjectionGuard.Gcost.guard_execute_bit_cost
#print axioms ProjectionGuard.Gcost.guard_execute_length

end ThresholdCounting
