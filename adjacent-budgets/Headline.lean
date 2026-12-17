module
public import CommonCharacterization
public import MixtureNP
public import ProductMachine

@[expose] public section
namespace Adjacent

/-- Theorem 1: one uniform evaluator and exact worst-case budget at all
lengths; one extra bit distinguishes the two inversion quantifier orders,
and two extra bits permit deterministic all-input selection. -/
theorem adjacent_budgets (ε : ℝ) (he : 0 < ε) : Common.Characterization ε :=
  Common.assemble ε he Mixture.language_np ProductMachine.inputs ProductMachine.outputs
    ProductMachine.program

#print Common.Characterization
#print axioms adjacent_budgets
end Adjacent
