module

public import ThreeSATBasis
public import ThreeSATCheck
public import ThreeSATLimit

@[expose] public section

namespace ThreeSAT

/-- Every acyclic full-binary-basis circuit deciding the manuscript's little-endian
encoding on `n = 3 m (w + 1)` bits, `m = 2^w - 1`, satisfies the claimed bound. -/
theorem binary_three_sat (w : ℕ) (hw : 30 ≤ w) (C : Circuit Finset.univ (SAT3 w)) :
    (5/2 : ℚ) * length w - 12 * clauses w * Nat.clog 2 w - 69 * clauses w ≤ C.size := by
  have lower := binary_three_sat_integer w hw C
  have q : (5 : ℚ) * length w ≤ 2 * C.size + 24 * clauses w * Nat.clog 2 w + 138 * clauses w :=
    by exact_mod_cast lower
  linarith

end ThreeSAT

#print axioms ThreeSAT.Gate.classify
#print axioms ThreeSAT.Gate.run_injective
#print axioms ThreeSAT.Gate.price_run
#print axioms ThreeSAT.Gate.nested_price
#print axioms ThreeSAT.Gate.mux_price
#print axioms ThreeSAT.Gate.opposite
#print axioms ThreeSAT.Circuit.fork_count
#print axioms ThreeSAT.Circuit.step_lemma
#print axioms ThreeSAT.weighted
#print axioms ThreeSAT.Circuit.schnorr
#print axioms ThreeSAT.Circuit.degree_bound
#print axioms ThreeSAT.full_degree_lower_bound
#print axioms ThreeSAT.Circuit.project
#print axioms ThreeSAT.projected_bound
#print axioms ThreeSAT.sparse_gadget
#print axioms ThreeSAT.Blocks.strategy
#print axioms ThreeSAT.Blocks.full
#print axioms ThreeSAT.input_size
#print axioms ThreeSAT.invalid
#print axioms ThreeSAT.finite_encoding
#print axioms ThreeSAT.embed_projection
#print axioms ThreeSAT.embed_correct
#print axioms ThreeSAT.Example.all_inputs
#print axioms ThreeSAT.parameter_bound
#print axioms ThreeSAT.binary_three_sat_integer
#print axioms ThreeSAT.binary_three_sat
#print axioms ThreeSAT.deficit_ratio
