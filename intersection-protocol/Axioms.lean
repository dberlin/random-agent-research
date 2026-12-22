import Basic
import Phase
import Main
import Promise
import Layer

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
#print axioms loss_mul
#print axioms frac_loss
#print axioms potential_step
#print axioms potential_init
#print axioms phases_le
#print axioms phases_le_packing
#print axioms promise_bits
#print axioms forbidden_sum
#print axioms greedy
#print axioms light_witness
#print axioms light_loss
#print axioms rect_disjoint_le
#print axioms Layer.decode_unique
#print axioms Layer.score_eq
#print axioms Layer.missing_card
#print axioms Layer.lower_bounds
#print axioms Layer.prefix_test
#print axioms Layer.load_sum
#print axioms Layer.uniform_bound
#print axioms Layer.light_many
#print axioms Layer.shield_step
