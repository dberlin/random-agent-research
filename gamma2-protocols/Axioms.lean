import Walsh
import Tree
import TwoRound
import Completion
import Agreement
import XorBound
import Hadamard

/-! Axiom report for the main theorems: each should use only `propext`, `Classical.choice` and
`Quot.sound`. -/

open Gamma2Protocols

#print axioms VTree.weighted_fact
#print axioms VTree.theorem1
#print axioms VTree.lsum_eq
#print axioms VTree.energy_eq
#print axioms VTree.sign_fact
#print axioms simplex_ip
#print axioms simplex_sum
#print axioms alice_sum
#print axioms alice_orth
#print axioms bob_sum
#print axioms bob_orth
#print axioms leaf_entry
#print axioms leaf_entry_pm
#print axioms lam_sq_le
#print axioms unit_vectors
#print axioms variance_eq
#print axioms quad_le
#print axioms completion_psd
#print axioms zsum_zero
#print axioms bob_family_gram
#print axioms bob_family_sum
#print axioms alice_family_orth
#print axioms alice_family_sum
#print axioms family_leaf_value
#print axioms desc_unique
#print axioms dual_bound
#print axioms agreement_price
#print axioms proj_bound
#print axioms proj_xor
#print axioms xor_fact
#print axioms VTree.agreement_leaves
#print axioms hadamard_fact
#print axioms ip_leaves
#print axioms wnorm_eq_sign
#print axioms simplex_self
#print axioms simplex_ne
#print axioms leaf_entry_sign
#print axioms Fact.balance
#print axioms family_leaf
#print axioms wc_proj
#print axioms parseval_wc
#print axioms core_prod
