import Basic
import Phase
import Main
import Promise
import Layer
import Threshold
import Schedule
import Window
import AllSizes
import JointRow
import Deterministic
import Large
import Incidence
import Complexity
import LayerPacking
import Indexed

/-! Axiom report for the main theorems: each should use only `propext`, `Classical.choice` and
`Quot.sound`. -/

open IntersectionProtocol

#print axioms JointRow.row_failure
#print axioms JointRow.public_array
#print axioms JointRow.common_row
#print axioms JointRow.signed_cap
#print axioms JointRow.mask_column
#print axioms JointRow.reset_residue
#print axioms JointRow.reset_bit
#print axioms JointRow.reset_suffix
#print axioms JointRow.strict_cut
#print axioms JointRow.cut_halve
#print axioms JointRow.cut_terminal
#print axioms JointRow.shared_cost

#print axioms AllSizes.Formula.ordered
#print axioms AllSizes.unary_advantage
#print axioms AllSizes.aligned_report
#print axioms AllSizes.matching_charge
#print axioms AllSizes.physical_flag
#print axioms AllSizes.restore_suffix
#print axioms AllSizes.halve
#print axioms AllSizes.terminal_bracket
#print axioms AllSizes.types_restrict
#print axioms AllSizes.retain_window
#print axioms AllSizes.all_size_cost
#print axioms AllSizes.target_cost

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
#print axioms partition_protocol
#print axioms Can.send
#print axioms Can.follow
#print axioms Can.report
#print axioms packing_attained
#print axioms packing_no
#print axioms IsWitness.embed
#print axioms Pool.phase_tree
#print axioms promise_protocol
#print axioms Rectangle.pairs_card
#print axioms Rectangle.leaf
#print axioms Rectangle.tree_bound
#print axioms Rectangle.shared_index
#print axioms promise_lower
#print axioms Buckets.code
#print axioms Buckets.alphabet
#print axioms Buckets.sketch
#print axioms Layer.cut
#print axioms Layer.Loads.choose
#print axioms Layer.Loads.negative
#print axioms Layer.prefix_tree
#print axioms Layer.Loads.phase
#print axioms Layer.Loads.recover
#print axioms Layer.recovery_protocol
#print axioms Layer.recovery_gap
#print axioms Layer.recoveryBits_le
#print axioms Core.select
#print axioms Core.no_full
#print axioms Core.requests
#print axioms Core.protocol
#print axioms Layer.large_protocol
#print axioms Blocks.test
#print axioms Blocks.coarse
#print axioms Blocks.fine
#print axioms Blocks.search
#print axioms Blocks.Dictionary.locate
#print axioms Blocks.Dictionary.core
#print axioms Blocks.dictionary_protocol
#print axioms Blocks.Approximate.deduplicate
#print axioms Blocks.Approximate.core
#print axioms Blocks.indexed_protocol
#print axioms Threshold.bisect_tree
#print axioms Threshold.selected_tree
#print axioms Types.dictionary
#print axioms Types.selection_le
#print axioms Types.protocol
#print axioms main_complexity
#print axioms packing_pos
#print axioms packing_bits
#print axioms promise_complexity
#print axioms Core.attained
#print axioms Core.embedding
#print axioms Core.layer_lower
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
#print axioms Window.incidence_sum
#print axioms Window.Cover.residual
#print axioms Window.Cover.integrate
#print axioms Window.Cover.card_bound
#print axioms Window.Cover.tail
#print axioms Window.Cover.verified_step
#print axioms Window.narrow_adjacent
#print axioms Window.shortcut
#print axioms Window.bracket_exit
#print axioms Window.maximum_charge
#print axioms Window.restart_bound
#print axioms Window.envelope_bounds
#print axioms Window.score_budget
#print axioms Window.report_cap
#print axioms Window.exact_upper
#print axioms Window.large_step
#print axioms Window.Cover.fine_pass
#print axioms Window.conditional_load
#print axioms Window.role_test
#print axioms Window.negative_grid
#print axioms Window.select_separators
#print axioms Window.private_budgets
#print axioms Window.uniform_mass
#print axioms Window.physical_roles
#print axioms Window.physical_load
#print axioms Window.physical_caps
#print axioms Window.window_loads
#print axioms Window.window_separation
