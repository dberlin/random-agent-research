import Basic
import Phase
import Main
import Promise
import Layer
import Threshold
import Schedule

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
#print axioms Schedule.sparse_schedule
#print axioms Schedule.incidence_bound
#print axioms Schedule.tuple_charge
#print axioms Schedule.uniform_copies
#print axioms Schedule.type_average
#print axioms Schedule.mismatch_schedule
#print axioms Schedule.fine_schedule
#print axioms Threshold.message_le
#print axioms Threshold.bisect_bound
#print axioms Threshold.distance_eq
#print axioms Threshold.triangle
#print axioms Threshold.sparse_count
#print axioms Threshold.ball_count
#print axioms Threshold.hamming_code
#print axioms Threshold.signed_selection
#print axioms Threshold.report_eq
#print axioms Threshold.recover
#print axioms Threshold.alphabet_bits
#print axioms Threshold.grid_count
#print axioms Threshold.type_test
#print axioms Threshold.pure_of_cover
#print axioms Threshold.grid_bounds
#print axioms Threshold.tuple_recovery
#print axioms Threshold.verified_recovery
#print axioms Threshold.fine_budget
#print axioms Threshold.disjoint_load
#print axioms Threshold.incidence_core
