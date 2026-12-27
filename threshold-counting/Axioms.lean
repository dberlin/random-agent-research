module

public import Monomials
public import SamplingList
public import RationalGreedy
public import RationalProduct
public import RationalStep
public import RationalLoop
public import RationalSupport
public import RationalRoster
public import RationalExecute
public import RationalQueries
public import GaussianHybrid
public import GaussianPolynomial
public import GaussianAtomic
public import GaussianGrid
public import GaussianWeights
public import GaussianCells
public import GaussianMass
public import GaussianExecute
public import RationalWidth
public import GaussianWidth
public import SelectionWidth
public import PhaseWidth
public import BudgetWidth
public import CompiledWidth
public import InvocationWidth
public import SamplingWidth
public import PanelCost

@[expose] public section

#print axioms ThresholdCounting.ProductPanel.PanelCost.boxes_length
#check ThresholdCounting.ProductPanel.PanelCost.enumeration
#print axioms ThresholdCounting.ProductPanel.PanelCost.enumeration
#check ThresholdCounting.ProductPanel.PanelCost.invocation
#print axioms ThresholdCounting.ProductPanel.PanelCost.invocation

#print axioms ThresholdCounting.samplingList_pos
#print axioms ThresholdCounting.listWeight_support
#print axioms ThresholdCounting.ProductPanel.raw_pos
#check ThresholdCounting.SampleWidth.operands
#print axioms ThresholdCounting.SampleWidth.operands
#print axioms ThresholdCounting.SampleWidth.occurrence
#check ThresholdCounting.ProductPanel.raw_width
#print axioms ThresholdCounting.ProductPanel.raw_width

#print axioms ThresholdCounting.ProductPanel.compile_entry
#print axioms ThresholdCounting.ProductPanel.Invocation.paths
#print axioms ThresholdCounting.ProductPanel.Invocation.bounds
#print axioms ThresholdCounting.ProductPanel.prepared_payload
#check ThresholdCounting.ProductPanel.execute_comparisons
#print axioms ThresholdCounting.ProductPanel.execute_comparisons

#print axioms ThresholdCounting.frequency_fits
#print axioms ThresholdCounting.ProductPanel.settings_cover
#print axioms ThresholdCounting.ProductPanel.settings_length
#print axioms ThresholdCounting.ProductPanel.localRows_cover
#print axioms ThresholdCounting.ProductPanel.local_payload
#print axioms ThresholdCounting.ProductPanel.compile_payload
#check ThresholdCounting.ProductPanel.compiled_mean
#print axioms ThresholdCounting.ProductPanel.compiled_mean
#check ThresholdCounting.ProductPanel.compiled_comparison
#print axioms ThresholdCounting.ProductPanel.compiled_comparison

#print axioms ThresholdCounting.ProductPanel.BudgetPath.bounds
#check ThresholdCounting.ProductPanel.BudgetPath.tolerance_bits
#print axioms ThresholdCounting.ProductPanel.BudgetPath.tolerance_bits
#check ThresholdCounting.ProductPanel.BudgetPath.list_length
#print axioms ThresholdCounting.ProductPanel.BudgetPath.list_length

#print axioms ThresholdCounting.Fits.fract
#print axioms ThresholdCounting.precision_width
#print axioms ThresholdCounting.PhaseWidth.arctan
#print axioms ThresholdCounting.PhaseWidth.angle_fits
#print axioms ThresholdCounting.PhaseWidth.series
#check ThresholdCounting.PhaseWidth.turn_bits
#print axioms ThresholdCounting.PhaseWidth.turn_bits

#print axioms ThresholdCounting.Fits.list_total
#print axioms ThresholdCounting.Selection.count_le
#print axioms ThresholdCounting.Selection.term
#print axioms ThresholdCounting.Selection.score
#print axioms ThresholdCounting.Selection.comparison
#print axioms ThresholdCounting.ProductPanel.measure_fits
#check ThresholdCounting.ProductPanel.recursive_comparison
#print axioms ThresholdCounting.ProductPanel.recursive_comparison

#print axioms ThresholdCounting.Fits.bits
#print axioms ThresholdCounting.Normal.partial_weight_bits
#print axioms ThresholdCounting.Normal.grid_bits
#print axioms ThresholdCounting.Normal.radius_bound

#print axioms ThresholdCounting.ProductPanel.Descends.width
#print axioms ThresholdCounting.ProductPanel.eval_bits
#print axioms ThresholdCounting.ProductPanel.mean_bits
#print axioms ThresholdCounting.ProductPanel.Descends.mean_payload

#print axioms ThresholdCounting.Normal.approx_error
#print axioms ThresholdCounting.Normal.rawWeight_error
#print axioms ThresholdCounting.Normal.shape_lipschitz
#print axioms ThresholdCounting.Normal.outside
#print axioms ThresholdCounting.Normal.quadrature
#print axioms ThresholdCounting.Normal.normalized_error
#print axioms ThresholdCounting.Normal.ray
#check ThresholdCounting.Normal.estimate_spec
#print axioms ThresholdCounting.Normal.estimate_spec

#print axioms ThresholdCounting.Independent.replace_preserving
#print axioms ThresholdCounting.Independent.replace_integral
#print axioms ThresholdCounting.Independent.switch
#print axioms ThresholdCounting.Independent.telescope
#print axioms ThresholdCounting.Independent.slice_degree
#print axioms ThresholdCounting.Independent.query_slice
#print axioms ThresholdCounting.Independent.query_measurable
#check ThresholdCounting.Independent.polynomial_product
#print axioms ThresholdCounting.Independent.polynomial_product
#print axioms ThresholdCounting.Grid.law_pi
#print axioms ThresholdCounting.Grid.expectation_event
#print axioms ThresholdCounting.Grid.used_le
#print axioms ThresholdCounting.Grid.monomial_value
#print axioms ThresholdCounting.Grid.query_value
#check ThresholdCounting.Grid.estimate_error
#print axioms ThresholdCounting.Grid.estimate_error
#check ThresholdCounting.Grid.estimate_spec
#print axioms ThresholdCounting.Grid.estimate_spec

#print axioms ThresholdCounting.ProductPanel.active_valid
#print axioms ThresholdCounting.ProductPanel.split
#print axioms ThresholdCounting.ProductPanel.child_valid
#print axioms ThresholdCounting.ProductPanel.child_value
#print axioms ThresholdCounting.ProductPanel.child_length
#print axioms ThresholdCounting.ProductPanel.realMean_cast
#print axioms ThresholdCounting.Roster.cache_eq
#print axioms ThresholdCounting.ProductPanel.kernel_error
#print axioms ThresholdCounting.ProductPanel.step_error
#print axioms ThresholdCounting.ProductPanel.count_eq
#print axioms ThresholdCounting.ProductPanel.loop_error
#print axioms ThresholdCounting.Roster.cache_cost
#print axioms ThresholdCounting.ProductPanel.step_cost
#print axioms ThresholdCounting.ProductPanel.loop_cost
#print axioms ThresholdCounting.ProductPanel.compress_cost
#check ThresholdCounting.ProductPanel.compress_cost_bound
#print axioms ThresholdCounting.ProductPanel.compress_cost_bound
#check ThresholdCounting.ProductPanel.compress_error
#print axioms ThresholdCounting.ProductPanel.compress_error
#print axioms ThresholdCounting.ProductPanel.repair_pos
#print axioms ThresholdCounting.ProductPanel.repair_law
#check ThresholdCounting.ProductPanel.supported_compression
#print axioms ThresholdCounting.ProductPanel.supported_compression
#print axioms ThresholdCounting.ProductPanel.box_mem
#print axioms ThresholdCounting.ProductPanel.raw_weight
#print axioms ThresholdCounting.ProductPanel.support_iff
#print axioms ThresholdCounting.ProductPanel.panelRoster_size
#print axioms ThresholdCounting.joint_for_list
#print axioms ThresholdCounting.ProductPanel.compile_valid
#print axioms ThresholdCounting.ProductPanel.compile_value
#check ThresholdCounting.ProductPanel.execute_spec
#print axioms ThresholdCounting.ProductPanel.execute_spec
#print axioms ThresholdCounting.ProductPanel.execute_cost
#print axioms ThresholdCounting.ProductPanel.solve_spec
#check ThresholdCounting.ProductPanel.tables_spec
#print axioms ThresholdCounting.ProductPanel.tables_spec

#print axioms ThresholdCounting.score_error
#print axioms ThresholdCounting.greedy_exists
#print axioms ThresholdCounting.Greedy.compress
#print axioms ThresholdCounting.firstMinimum_le
#print axioms ThresholdCounting.rationalDraws_spec
#print axioms ThresholdCounting.rationalDraws_mix
#check ThresholdCounting.rational_selection
#print axioms ThresholdCounting.rational_selection
#print axioms ThresholdCounting.greedy_energy
#print axioms ThresholdCounting.gram_energy
#print axioms ThresholdCounting.gram_accuracy
#print axioms ThresholdCounting.restore_contraction
#print axioms ThresholdCounting.compression_budget
#print axioms ThresholdCounting.empirical_mass
#print axioms ThresholdCounting.simultaneous_compression
#print axioms ThresholdCounting.depth_cost
#print axioms ThresholdCounting.telescope
#print axioms ThresholdCounting.product_error
#print axioms ThresholdCounting.halfPeriod_iff
#print axioms ThresholdCounting.expansion_transfer
#print axioms ThresholdCounting.threshold_transfer
#print axioms ThresholdCounting.boundary_control
#print axioms ThresholdCounting.polynomial_boundary
#print axioms ThresholdCounting.Factors.split
#print axioms ThresholdCounting.refresh
#print axioms ThresholdCounting.realize_counts
#print axioms ThresholdCounting.entry_error
#print axioms ThresholdCounting.prefix_compress
#print axioms ThresholdCounting.recursive_compression
#print axioms ThresholdCounting.joint_counting
#print axioms ThresholdCounting.calls_bound
#print axioms ThresholdCounting.carry_turn
#print axioms ThresholdCounting.packed_expansion
#print axioms ThresholdCounting.packed_sampling
#print axioms ThresholdCounting.box_error
#print axioms ThresholdCounting.packed_counting
#print axioms ThresholdCounting.invert
#print axioms ThresholdCounting.harmonic_dyadic
#print axioms ThresholdCounting.variation
#print axioms ThresholdCounting.twisted_expansion
#print axioms ThresholdCounting.odd_signed
#print axioms ThresholdCounting.dyadic_sum
#print axioms ThresholdCounting.scalar_bound
#print axioms ThresholdCounting.scalar_jump
#print axioms ThresholdCounting.thresholdDigit
#print axioms ThresholdCounting.threshold_identity
#print axioms ThresholdCounting.packed_mean
#print axioms ThresholdCounting.volume_bound
#print axioms ThresholdCounting.box_card
#print axioms ThresholdCounting.panel_parameters
#print axioms ThresholdCounting.joint_identity
#print axioms ThresholdCounting.weight_bound
#print axioms ThresholdCounting.packed_phases
#print axioms ThresholdCounting.rounding_precision
#print axioms ThresholdCounting.local_factorization
#print axioms ThresholdCounting.integer_counting_of_bias
#print axioms ThresholdCounting.prime_bound
#print axioms ThresholdCounting.few_divisors
#print axioms ThresholdCounting.shift_bound
#print axioms ThresholdCounting.floor_error
#print axioms ThresholdCounting.sampler_mass
#print axioms ThresholdCounting.sampler_support
#print axioms ThresholdCounting.sampler_bias
#print axioms ThresholdCounting.cyclic_valid
#print axioms ThresholdCounting.progression_sampler
#print axioms ThresholdCounting.samplingList_length
#print axioms ThresholdCounting.samplingList_weight
#print axioms ThresholdCounting.cyclicList_weight
#print axioms ThresholdCounting.progressionList_valid
#print axioms ThresholdCounting.panel_size
#print axioms ThresholdCounting.integer_counting
#print axioms ThresholdCounting.supported_list
#print axioms ThresholdCounting.panel_calls
#print axioms ThresholdCounting.rationalTurn_spec
#print axioms ThresholdCounting.rationalTurn_precision
#print axioms ThresholdCounting.rationalLocalPhase_spec
#print axioms ThresholdCounting.rationalLocalPhase_counting
#print axioms ThresholdCounting.rational_panel
#print axioms ThresholdCounting.threshold_score
#print axioms ThresholdCounting.threshold_answers
#print axioms ThresholdCounting.extraBits_minimal
#print axioms ThresholdCounting.table_width_le
#print axioms ThresholdCounting.Monomial.value_eq
#print axioms ThresholdCounting.monomial_width_le
#print axioms ThresholdCounting.fraction_counting_of_bound
#print axioms ThresholdCounting.rational_counting
#print axioms ThresholdCounting.monomial_counting
