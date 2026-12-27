import Walsh
import Interp
import Covers
import Bounds
import SortControl
import Strong
import ListBound
import Overlap
import WidthOne
import BlockParity
import CommonMask
import SharpMask
import Quarter
import Gluing
import Peeling
import Ratio
import Entropy
import SpectralTail
import Spectrum
import MaskEntropy
import Incidence
import SmallFloor
import Headlines
import Codimension
import Halve
import BadAnswers
import CutGap
import RatioEnds
import BitLedger
import RatioRun
import RatioHeadline
import LinearPieces
import ProtocolRank
import LinearCommunication
import LogCommunication
import EntropyHeadlines
import Punctured
import FirstCommunication
import ProjectionCharge
import LiteralCharge
import ProjectionPacking
import CoordinateRank
import PacketTransversal
import QuotientBits
import PacketGap
import ResidualOverlap
import WeightedPower
import Damping
import RenyiPullback
import RenyiNorms
import RenyiEntropy
import RenyiPacket
import DimPolynomial
import DimLayer
import DimCoset
import DimGreedy
import DimTen
import DimEleven
import DimLocal
import DimTwelve
import RowCode
import PeelTail
import Padding
import PaddingEntropy
import PaddingClass
import ListAux
import ListCore
import ListLaw
import ListResample
import ListNowhere
import EntGenBasic
import EntGenFiber
import EntGenSlice
import EntGenDeficit
import EntGenCount
import EntGenSteps
import EntropyGeneral

/-! Axiom report for the main theorems: each should use only `propext`, `Classical.choice` and
`Quot.sound`. -/

open AffineCoverRank

#print axioms Octet.charge
#print axioms Quarter.single
#print axioms Quarter.mean
#print axioms Quarter.normal
#print axioms Quarter.even_three

#print axioms Gluing.sum_loss
#print axioms Gluing.sum_double_loss
#print axioms Gluing.triple_cancel
#print axioms Gluing.frequent_term
#print axioms Gluing.minimizer_glues
#print axioms Gluing.sparse_gluing
#print axioms Gluing.vanishing_lower
#print axioms Gluing.push_walsh_zero
#print axioms Gluing.direct_sum_cover
#print axioms Gluing.affine_gluing
#print axioms Flats.sp_affine
#print axioms Flats.subslice
#print axioms Flats.select
#print axioms Flats.spread_transfer
#print axioms Flats.bits_super
#print axioms Flats.bits_rank
#print axioms Flats.Spread.increment
#print axioms Flats.triple_match
#print axioms Flats.frequent
#print axioms Flats.spread_gluing
#print axioms Flats.mere_cover
#print axioms Flats.affine_cover
#print axioms Flats.parity_cover
#print axioms Flats.small_floor
#print axioms Flats.small_floor_product
#print axioms Flats.piece_charge
#print axioms Flats.isolate_sample
#print axioms Flats.private_flats
#print axioms Flats.dense_piece
#print axioms Flats.codimension_direct
#print axioms Flats.codimension_rank
#print axioms Flats.equation_error
#print axioms Flats.combined_error
#print axioms Flats.inconsistent_stop
#print axioms Flats.long_stop
#print axioms Flats.projected_tests
#print axioms Flats.batch
#print axioms Flats.separate_answers
#print axioms Flats.joint_hash
#print axioms Flats.restrict_flat
#print axioms Flats.restricted_rank
#print axioms Flats.hashed_batch
#print axioms Flats.select_scopes
#print axioms Flats.flatten_scopes
#print axioms Flats.image_rank
#print axioms Flats.small_test
#print axioms Flats.halve

#print axioms sum_chi
#print axioms walsh_inversion
#print axioms parseval
#print axioms char_submatrix_rank
#print axioms fiber_rank
#print axioms sp_mul_le
#print axioms sp_add_le
#print axioms sp_sum_le
#print axioms telescope
#print axioms signed_partition
#print axioms commutator_vanishes
#print axioms prod_one_sub_le
#print axioms owner_gap
#print axioms local_charge
#print axioms first_hit_independent
#print axioms prod_affine_mem_lowDeg
#print axioms finrank_lowDeg_le
#print axioms first_hit_count
#print axioms second_moment
#print axioms hit_lower
#print axioms small_owner_mass
#print axioms clock_tail
#print axioms tail_sum
#print axioms dyadic_sum
#print axioms greedy_count
#print axioms absorb
#print axioms count_bound
#print axioms binom_sum_le
#print axioms codim_choice
#print axioms codim_arith
#print axioms coordinate_arith
#print axioms coordinate_poly
#print axioms sort_walsh
#print axioms sort_sp
#print axioms sortSparsity_eq
#print axioms sort_log_le
#print axioms kl_bad_atoms
#print axioms kl_bad_atoms_bits
#print axioms bad_offset_count
#print axioms cut_cost
#print axioms retained_gap
#print axioms retract_char
#print axioms inconsistent_bound
#print axioms retract_test
#print axioms hash_budget
#print axioms dyadic_weights
#print axioms strong_absorb
#print axioms strong_poly
#print axioms uncertainty
#print axioms vanish_of_sparse
#print axioms completion
#print axioms intersection_arith
#print axioms markov_finset
#print axioms initial_miss
#print axioms pair_failure
#print axioms failure_amplify
#print axioms list_step
#print axioms list_ratio
#print axioms sixtyfive_le
#print axioms initial_a
#print axioms initial_list
#print axioms final_bound
#print axioms overlap_supermodular
#print axioms overlap_packet_bound
#print axioms affine_bit_mask
#print axioms walsh_parityMask
#print axioms walsh_flatLabel
#print axioms flatLabel_energy
#print axioms flatLabel_mask_energy
#print axioms width_one_mean
#print axioms width_one
#print axioms width_one_sharp
#print axioms BlockParity.primary
#print axioms BlockParity.gluing
#print axioms CommonMask.balanced
#print axioms CommonMask.rigidity
#print axioms CommonMask.support
#print axioms CommonMask.size
#print axioms CommonMask.range_energy
#print axioms SharpMask.coverage
#print axioms SharpMask.matrix_entry
#print axioms SharpMask.rigidity
#print axioms SharpMask.support
#print axioms SharpMask.size
#print axioms SharpMask.outside
#print axioms width_two_obstruction
#print axioms punctured_sp
#print axioms punctured_product
#print axioms punctured_cover
#print axioms terminal_accepts
#print axioms cover_P_bound
#print axioms onelog_input
#print axioms logb_le_four_rpow
#print axioms onelog_poly
#print axioms ratio_width_bound
#print axioms ratio_list_input
#print axioms ratio_absorb
#print axioms ratio_bound
#print axioms rank_ge_frobenius
#print axioms orthonormal_restrict_rank
#print axioms heavy_energy
#print axioms heavy_markov
#print axioms heavy_card
#print axioms heavy_mass
#print axioms light_le_five_kl
#print axioms bad_fiber_mass
#print axioms bad_sums
#print axioms slice_arith
#print axioms entropy_assembly
#print axioms mul_logb_inv_le
#print axioms entropy_main_form
#print axioms entropy_theta_form
#print axioms entropy_theta_const
#print axioms entropy_eighth
#print axioms logb_le_three_quarters
#print axioms logb_le_lin
#print axioms entropy_rank_cor
#print axioms entropy_power
#print axioms entropy_half
#print axioms entropy_comm_arith
#print axioms walsh_conv
#print axioms conv_energy_le
#print axioms sum_table_eq
#print axioms rank_add_le'
#print axioms tail_rank
#print axioms tail_decay
#print axioms gibbs
#print axioms shell_count
#print axioms shell_fiber_card
#print axioms entropy_of_tails
#print axioms ent_const
#print axioms entropy_of_tail_ineq
#print axioms ent_power
#print axioms ent_comm
#print axioms Peeling.sp_pullback
#print axioms Peeling.HasWidth.sp_compl
#print axioms Peeling.weighted_choice
#print axioms Peeling.residual_energy
#print axioms Peeling.residual_sp
#print axioms Peeling.removed_sum
#print axioms Peeling.removed_sp
#print axioms Peeling.greedy_peeling
#print axioms spectral_entropy_rank
#print axioms spectral_support_power
#print axioms Peeling.mask_entropy
#print axioms Peeling.width_entropy
#print axioms Incidence.identity
#print axioms Incidence.rigidity
#print axioms Flats.count_rank
#print axioms Flats.list_bound
#print axioms Flats.single_log
#print axioms Flats.polynomial_pieces
#print axioms Flats.potential_start
#print axioms Flats.potential_mono
#print axioms Flats.potential_super
#print axioms Flats.stabilize
#print axioms Flats.compatible_gain
#print axioms Flats.cell_gain
#print axioms Flats.residual_partition
#print axioms Flats.residual_dim
#print axioms Flats.bad_answers
#print axioms Flats.stabilize_budget
#print axioms Flats.dimension_budget
#print axioms Flats.first_sparse
#print axioms Flats.dense_fiber_charge
#print axioms Flats.cut_start
#print axioms Flats.CutState.restrict
#print axioms Flats.CutState.cut
#print axioms Flats.CutState.gap
#print axioms Flats.CutState.gap_floor
#print axioms Flats.initial_mask
#print axioms Flats.stabilize_slice
#print axioms Flats.scope_comp
#print axioms Flats.shrink_width
#print axioms Flats.ColumnData.start
#print axioms Flats.ColumnData.step
#print axioms Flats.ColumnData.finish
#print axioms Flats.bit_choice
#print axioms Flats.count_choice
#print axioms Flats.rank_choice
#print axioms Flats.mask_budget
#print axioms Flats.credit_pos
#print axioms Flats.credit_step
#print axioms Flats.credit_cap
#print axioms Flats.ColumnData.run
#print axioms Flats.start_constants
#print axioms Flats.cover_strict
#print axioms Flats.ratio_parameters
#check Flats.ratio_rank
#print axioms Flats.ratio_rank
#print axioms Flats.compare_ratio
#print axioms Flats.piece_price
#print axioms Flats.strong_rank
#print axioms Flats.linear_pieces
#print axioms Flats.optimal_protocol
#print axioms Flats.rank_comm
#print axioms Flats.positive_comm
#print axioms Flats.send_row
#print axioms Flats.sign_protocol
#print axioms Flats.linear_communication
#print axioms Flats.full_support_rank
#check Flats.strong_rank
#check Flats.linear_pieces
#check Flats.linear_communication
#check Flats.full_support_rank
#check Flats.polynomial_communication
#check Flats.codimension_communication
#print axioms Flats.codim_price
#print axioms Flats.loglog_one
#print axioms Flats.invert_log_price
#print axioms Flats.polynomial_communication
#print axioms Flats.codimension_communication
#check Flats.spectral_piece_bounds
#check Flats.spectral_rank_powers
#check Flats.spectral_communication
#print axioms Flats.spectral_cap
#print axioms Flats.entropy_compare
#print axioms Flats.spectral_piece_bounds
#print axioms Flats.spectral_rank_powers
#print axioms Flats.spectral_communication
#check Flats.puncture_all
#check Flats.first_communication
#print axioms Flats.grass_nonempty
#print axioms Flats.uniform_outside
#print axioms Flats.puncture_width
#print axioms Flats.puncture_support
#print axioms Flats.puncture_product
#print axioms Flats.puncture_all
#print axioms Flats.first_price
#print axioms Flats.first_communication
#check Flats.fiber_energy
#check Flats.projection_charge
#print axioms Flats.shift_multiplier
#print axioms Flats.fiber_energy
#print axioms Flats.projection_charge
#print axioms Flats.literal_charge
#print axioms Flats.projection_packing
#check Flats.coordinate_rank
#print axioms Flats.transport_basis
#print axioms Flats.literal_count
#print axioms Flats.light_load
#print axioms Flats.heavy_count
#print axioms Flats.coordinate_rank
#print axioms Flats.walsh_shiftFilter
#print axioms Flats.packet_transversal
#print axioms Flats.quotient_bits
#print axioms Flats.walsh_packet
#print axioms Flats.packet_point
#print axioms Flats.packet_survival
#print axioms Flats.packet_gap
#check Flats.residual_overlap
#print axioms Flats.residual_maximum
#print axioms Flats.overlap_exit
#print axioms Flats.residual_overlap
#check Flats.weighted_power
#print axioms Flats.priced_cover
#print axioms Flats.parity_fibers
#print axioms Flats.power_price
#print axioms Flats.weighted_power


-- Added in the completion session (Theorems 10-13, Proposition 1, Proposition 2,
-- the peeling tail, the nowhere-zero clause of Theorem 5).
#check @AffineCoverRank.Damping.exists_damping
#print axioms AffineCoverRank.Damping.exists_damping
#check @AffineCoverRank.Damping.csum_damp_le
#print axioms AffineCoverRank.Damping.csum_damp_le
#check @AffineCoverRank.Damping.abs_damp_le
#print axioms AffineCoverRank.Damping.abs_damp_le
#check @AffineCoverRank.Renyi.V_pull_le
#print axioms AffineCoverRank.Renyi.V_pull_le
#check @AffineCoverRank.Renyi.V_pullback_sq_le
#print axioms AffineCoverRank.Renyi.V_pullback_sq_le
#check @AffineCoverRank.Renyi.shannon_le_renyi
#print axioms AffineCoverRank.Renyi.shannon_le_renyi
#check @AffineCoverRank.Renyi.renyi_affine_pullbacks
#print axioms AffineCoverRank.Renyi.renyi_affine_pullbacks
#check @AffineCoverRank.Renyi.renyi_packet
#print axioms AffineCoverRank.Renyi.renyi_packet
#check @AffineCoverRank.Dim.affine_subst
#print axioms AffineCoverRank.Dim.affine_subst
#check @AffineCoverRank.Dim.layer_one
#print axioms AffineCoverRank.Dim.layer_one
#check @AffineCoverRank.Dim.layer_two
#print axioms AffineCoverRank.Dim.layer_two
#check @AffineCoverRank.Dim.transfer
#print axioms AffineCoverRank.Dim.transfer
#check @AffineCoverRank.Dim.minority
#print axioms AffineCoverRank.Dim.minority
#check @AffineCoverRank.Dim.level_one_coset
#print axioms AffineCoverRank.Dim.level_one_coset
#check @AffineCoverRank.Dim.fourth_moment
#print axioms AffineCoverRank.Dim.fourth_moment
#check @AffineCoverRank.Dim.light_squares
#print axioms AffineCoverRank.Dim.light_squares
#check @AffineCoverRank.Dim.greedy_dual
#print axioms AffineCoverRank.Dim.greedy_dual
#check @AffineCoverRank.Dim.enumerate
#print axioms AffineCoverRank.Dim.enumerate
#check @AffineCoverRank.Dim.light_family
#print axioms AffineCoverRank.Dim.light_family
#check @AffineCoverRank.Dim.determined
#print axioms AffineCoverRank.Dim.determined
#check @AffineCoverRank.Dim.theorem_ten
#print axioms AffineCoverRank.Dim.theorem_ten
#check @AffineCoverRank.Dim.theorem_eleven
#print axioms AffineCoverRank.Dim.theorem_eleven
#check @AffineCoverRank.Dim.local_first
#print axioms AffineCoverRank.Dim.local_first
#check @AffineCoverRank.Dim.light_sum
#print axioms AffineCoverRank.Dim.light_sum
#check @AffineCoverRank.Dim.dim_first
#print axioms AffineCoverRank.Dim.dim_first
#check @AffineCoverRank.Dim.dim_second
#print axioms AffineCoverRank.Dim.dim_second
#check @AffineCoverRank.Dim.dim_uniform
#print axioms AffineCoverRank.Dim.dim_uniform
#check @AffineCoverRank.Dim.dim_headline
#print axioms AffineCoverRank.Dim.dim_headline
#check @AffineCoverRank.Dim.sparsity_headline
#print axioms AffineCoverRank.Dim.sparsity_headline
#check @AffineCoverRank.Dim.theorem_twelve
#print axioms AffineCoverRank.Dim.theorem_twelve
#check @AffineCoverRank.Dim.twelve_hypotheses_satisfiable
#print axioms AffineCoverRank.Dim.twelve_hypotheses_satisfiable
#check @AffineCoverRank.RowCode.shifts
#print axioms AffineCoverRank.RowCode.shifts
#check @AffineCoverRank.RowCode.column_basis
#print axioms AffineCoverRank.RowCode.column_basis
#check @AffineCoverRank.RowCode.encoding_rows
#print axioms AffineCoverRank.RowCode.encoding_rows
#check @AffineCoverRank.Peeling.peel_tail
#print axioms AffineCoverRank.Peeling.peel_tail
#check @AffineCoverRank.Peeling.peel_tail_rearranged
#print axioms AffineCoverRank.Peeling.peel_tail_rearranged
#check @AffineCoverRank.Peeling.width_tail
#print axioms AffineCoverRank.Peeling.width_tail
#check @AffineCoverRank.Peeling.width_tail_rearranged
#print axioms AffineCoverRank.Peeling.width_tail_rearranged
#check @AffineCoverRank.Peeling.coverage_one
#print axioms AffineCoverRank.Peeling.coverage_one
#check @AffineCoverRank.Peeling.width_zero
#print axioms AffineCoverRank.Peeling.width_zero
#check @AffineCoverRank.Padding.pad_pieces
#print axioms AffineCoverRank.Padding.pad_pieces
#check @AffineCoverRank.Padding.pad_codim
#print axioms AffineCoverRank.Padding.pad_codim
#check @AffineCoverRank.Padding.pad_floor
#print axioms AffineCoverRank.Padding.pad_floor
#check @AffineCoverRank.Padding.pad_rank
#print axioms AffineCoverRank.Padding.pad_rank
#check @AffineCoverRank.Padding.sp_padInd
#print axioms AffineCoverRank.Padding.sp_padInd
#check @AffineCoverRank.Padding.sp_padLabel
#print axioms AffineCoverRank.Padding.sp_padLabel
#check @AffineCoverRank.Padding.pad_density
#print axioms AffineCoverRank.Padding.pad_density
#check @AffineCoverRank.Padding.pad_entropy
#print axioms AffineCoverRank.Padding.pad_entropy
#check @AffineCoverRank.Padding.padding_consequence
#print axioms AffineCoverRank.Padding.padding_consequence
#check @AffineCoverRank.Padding.padding_fixed_pieces
#print axioms AffineCoverRank.Padding.padding_fixed_pieces
#check @AffineCoverRank.Padding.padding_polynomial_pieces
#print axioms AffineCoverRank.Padding.padding_polynomial_pieces
#check @AffineCoverRank.Flats.intersection
#print axioms AffineCoverRank.Flats.intersection
#check @AffineCoverRank.Flats.resample
#print axioms AffineCoverRank.Flats.resample
#check @AffineCoverRank.Flats.list_bound_nowhere
#print axioms AffineCoverRank.Flats.list_bound_nowhere
#check @AffineCoverRank.Flats.energy_rank
#print axioms AffineCoverRank.Flats.energy_rank
#check @AffineCoverRank.Flats.heavy_list
#print axioms AffineCoverRank.Flats.heavy_list
#check @AffineCoverRank.Flats.entropy_slices
#print axioms AffineCoverRank.Flats.entropy_slices
#check @AffineCoverRank.Flats.diverge_sum
#print axioms AffineCoverRank.Flats.diverge_sum
#check @AffineCoverRank.Flats.entropy_general
#print axioms AffineCoverRank.Flats.entropy_general
#check @AffineCoverRank.Flats.entropy_general_hypotheses
#print axioms AffineCoverRank.Flats.entropy_general_hypotheses
