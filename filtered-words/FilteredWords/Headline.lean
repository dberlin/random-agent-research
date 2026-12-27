module

public import FilteredWords.MainTheorem
public import FilteredWords.MatroidCounter
public import FilteredWords.Circuit
public import FilteredWords.GrammarFPRAS
public import FilteredWords.GrammarROABP
public import FilteredWords.GrammarParity
public import FilteredWords.GrammarMathlib
public import FilteredWords.ControlsLayers
public import FilteredWords.ControlsProgram
public import FilteredWords.ControlsTruncation

@[expose] public section

/-! # Headline results of the note FilteredWords.md and their axioms

* Theorem (§1), display (1), exact zero: `Program.estimator_theorem`
  (`Program.estimator_theorem_card` with `s` = number of gates); FPRAS `Program.fpras_filtered`;
  direct sampler `Program.sampler_filtered`; pointwise sampler `Program.pointwise_sampler_filtered`.
* §2 rank sampler: `thinRank_props`, `descending_layer`, `thinRank_length_le`, `list_recurrence`.
* §3 planting: `Program.planting`, `Program.Ex_Xw`, `Program.Zhat_eq_zero_iff`, `Program.flow_sum`.
* §4 first extras (main step): `Program.first_extras`.
* §5: `MomentEstimator.second_moment`, `fpras`, `K_choice`, `MomentEstimator.q_lower`,
  `MomentEstimator.tv_le_s_div_K`, `MomentEstimator.pooled_lower`, `MomentEstimator.pooled_upper`,
  `t_choice`, `roundProb_close`, `pstar_bound`.
* §6: `compress_linearIndependent_iff`, `compress_wedgeTest_ne_zero_iff`, `piTensorTest_ne_zero_iff`,
  `Counter.layered_counter`, `linear_extension_counter`, `counter_K_choice`,
  `binomial_records_lower_bound`, `Circuit.circuit_application`.
* §1 examples: `gram_fpras`, `roabp_fpras`, `parity_fpras`.
* §7 finite controls: `Controls.check_layers_eq`, `Controls.check_program_eq`,
  `Controls.check_truncation_eq`. -/

namespace FilteredWords

#print axioms Program.estimator_theorem
#print axioms Program.estimator_theorem_card
#print axioms Program.fpras_filtered
#print axioms Program.sampler_filtered
#print axioms Program.pointwise_sampler_filtered
#print axioms thinRank_props
#print axioms descending_layer
#print axioms thinRank_length_le
#print axioms list_recurrence
#print axioms Program.planting
#print axioms Program.Ex_Xw
#print axioms Program.Zhat_eq_zero_iff
#print axioms Program.flow_sum
#print axioms Program.first_extras
#print axioms MomentEstimator.second_moment
#print axioms fpras
#print axioms K_choice
#print axioms MomentEstimator.q_lower
#print axioms MomentEstimator.tv_le_s_div_K
#print axioms MomentEstimator.pooled_lower
#print axioms MomentEstimator.pooled_upper
#print axioms t_choice
#print axioms roundProb_close
#print axioms pstar_bound
#print axioms compress_linearIndependent_iff
#print axioms compress_wedgeTest_ne_zero_iff
#print axioms piTensorTest_ne_zero_iff
#print axioms Counter.layered_counter
#print axioms Counter.firstHit
#print axioms Counter.density_antitone
#print axioms Counter.neg_min_iff
#print axioms Counter.chernoff
#print axioms linear_extension_counter
#print axioms counter_K_choice
#print axioms binomial_records_lower_bound
#print axioms Circuit.circuit_application
#print axioms gram_fpras
#print axioms roabp_fpras
#print axioms parity_fpras
#print axioms Controls.check_layers_eq
#print axioms Controls.check_program_eq
#print axioms Controls.check_truncation_eq

end FilteredWords
