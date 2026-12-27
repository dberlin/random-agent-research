module
public import MonotoneSudan
public import SudanCP
public import SudanFramework
public import SudanResources

@[expose] public section

namespace Sudan

/-- Existential version using the published robust sunflower theorem
[Rao 2020; Bell–Chueluecha–Warnke 2021; Cavalar–Kumar–Rossman 2022].
The selected constant is fixed before the input length and all algorithms. -/
theorem explicit_family (spread : ∃ C, RobustSunflower C) :
    ∃ C : ℕ, RobustSunflower C ∧ (∀ N, Monotone (output C (N := N))) ∧
      (∀ N, ∀ x : Input N, ((Machine.run C x).bit = true ↔ fGS C x) ∧
        (Machine.run C x).profile.time * (N+1)^3 ≤ 10000*(N+1)^14) ∧
      0 < factor C ∧ ∀ N ≥ start C, ∀ n, Computes (N := N) n (fGS C) →
        Real.exp (rate N / factor C) ≤ sizeFloor (width C N) ∧ sizeFloor (width C N) ≤ n := by
  obtain ⟨C,r⟩ := spread
  refine ⟨C,r,monotone_output C,fun N x => ⟨(Machine.deterministicP C N x).1,
    Machine.scan_time C N x⟩,(theorem_one r).2.2.2.1,?_⟩
  intro N h n c
  have big := eventually_large r.1 h
  exact ⟨big.exp_rate,worst_case r big c⟩

end Sudan

#print axioms Sudan.explicit_family
#print axioms Sudan.inputEquiv
#print axioms Sudan.guarded
#print axioms Sudan.bits_exact
#print axioms Sudan.dimension
#print axioms Sudan.Binary.first_trial
#print axioms Sudan.Binary.size
#print axioms Sudan.grid_spec
#print axioms Sudan.monotone_output
#print axioms Sudan.Eliminate.correct
#print axioms Sudan.Solve.count_bounds
#print axioms Sudan.Solve.interpolated
#print axioms Sudan.RR.child_budget
#print axioms Sudan.RR.complete
#print axioms Sudan.RR.candidates_bound
#print axioms Sudan.RR.nodes_bound
#print axioms Sudan.Machine.all_boxes
#print axioms Sudan.Machine.deterministicP
#print axioms Sudan.Machine.storage
#print axioms Sudan.Machine.scan_time
#print axioms Sudan.RAM.num_bound
#print axioms Sudan.RAM.semantics
#print axioms Sudan.RAM.bounded
#print axioms Sudan.yes_joint
#print axioms Sudan.product_exists
#print axioms Sudan.ProductLaw.chernoff
#print axioms Sudan.no_tail
#print axioms Sudan.rare
#print axioms Sudan.DNF.join
#print axioms Sudan.DNF.pluck
#print axioms Sudan.DNF.truncate_error
#print axioms Sudan.Budgets.approximate
#print axioms Sudan.Budgets.dichotomy
#print axioms Sudan.Balance.layer_le
#print axioms Sudan.separation
#print axioms Sudan.deterministic_gap
#print axioms Sudan.randomized_gap
#print axioms Sudan.worst_case
#print axioms Sudan.worst_boolean
#print axioms Sudan.randomized
#print axioms Sudan.small_advantage
#print axioms Sudan.advantage_rate
#print axioms Sudan.tail_vanishes
#print axioms Sudan.theorem_one
#print axioms Sudan.theorem_two
#print axioms Sudan.CP.Dag.sides
#print axioms Sudan.CP.Dag.unsat
#print axioms Sudan.CP.uniform
#print axioms Sudan.CP.generate
#print axioms Sudan.CP.transfer
#print axioms Sudan.CP.lower
#print axioms Sudan.Folded.symbols
#print axioms Sudan.Folded.monomial_budget
#print axioms Sudan.Folded.unique
#print axioms Sudan.folded_barrier
#print axioms Sudan.Curve.interpolation
#print axioms Sudan.Curve.product_bound
#print axioms Sudan.ag_frame
#print axioms Sudan.curve_barrier
#print axioms Sudan.Ceiling.circuit
#print axioms Sudan.Ceiling.separator
#print axioms Sudan.Ceiling.of_boolean
#print axioms Sudan.Ceiling.of_real
#print axioms Sudan.general_ceiling
