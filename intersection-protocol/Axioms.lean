import Basic
import Phase
import Main

/-! Axiom report for the main theorems: each should use only `propext`, `Classical.choice` and
`Quot.sound`. -/

open IntersectionProtocol

#print axioms solvable_iff_protocol
#print axioms Solvable.card_le_pow
#print axioms Solvable.multiway
#print axioms Solvable.multiway_bob
#print axioms solvable_two_mul
#print axioms many_subsets
#print axioms stages
#print axioms inter_large
#print axioms crossed
#print axioms V_step
#print axioms V_lower
#print axioms V_upper
#print axioms count_contra
#print axioms iterate_empty
#print axioms phase
#print axioms phase_count
#print axioms main
#print axioms main_protocol
#print axioms lower
