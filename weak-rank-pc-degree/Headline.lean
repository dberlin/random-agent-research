module

public import WConsequences

@[expose] public section

/-! Public proof map. `pc_exact` and `ns_exact` characterize every degree
budget, with no external hypotheses. The static lower proof uses the
Fischer pairing in place of compact-group averaging. `KuniskyYu` is the
external real SoS lower bound used only by `real_separation`. -/

#print axioms WeakRank.pc_upper
#print axioms WeakRank.pc_lower
#print axioms WeakRank.pc_exact
#print axioms WeakRank.ns_upper
#print axioms WeakRank.ns_lower
#print axioms WeakRank.ns_exact
#print axioms WeakRank.rigidity
#print axioms WeakRank.static_drop
#print axioms WeakRank.pc_iff_static
#print axioms WeakRank.NS.toPC
#print axioms WeakRank.Inverse.not_static
#print axioms WeakRank.inverse_lower
#print axioms WeakRank.inverse_two
#print axioms WeakRank.inverse_two_exact
#print axioms WeakRank.gram_injective
#print axioms WeakRank.rank_vanishing
#print axioms WeakRank.gram_laplace
#print axioms WeakRank.Fischer.gram_adjoint
#print axioms WeakRank.Fischer.positive
#print axioms WeakRank.Fischer.Transport.separates
#print axioms WeakRank.Fischer.project
#print axioms WeakRank.Fischer.filtered_project
#print axioms WeakRank.Fischer.equation_pair
#print axioms WeakRank.real_separation
#print axioms WeakRank.separation_ratio
