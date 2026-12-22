import Walsh
import Autocorr
import Neumann
import Endpoint
import DualBound
import Profile
import Above
import Dual
import Shell

/-! Axiom report for the main theorems: each should use only `propext`, `Classical.choice` and
`Quot.sound`. -/

open WalshInverseNorm

#print axioms sum_chi
#print axioms inversion
#print axioms wc_mul
#print axioms wnorm_mul_le
#print axioms abs_le_wnorm
#print axioms wnorm_chi_sum
#print axioms wnorm_comp_le
#print axioms parseval
#print axioms wnorm_sq_le
#print axioms wc_corr
#print axioms ac_eq_card
#print axioms wc_ac
#print axioms wc_ac_nonneg
#print axioms wc_ac_zero
#print axioms wnorm_ac
#print axioms wnorm_inv_le
#print axioms wnorm_inv_le_of_floor
#print axioms wnorm_inv_le_sqrt
#print axioms resolvent_identity
#print axioms Smat_psd
#print axioms Smat_colsum
#print axioms endpoint_quadratic
#print axioms endpoint_half
#print axioms holder_two
#print axioms two_point_max
#print axioms rpow_split
#print axioms dual_abstract
#print axioms wnorm_inv_dual
#print axioms dual_half_arith
#print axioms wnorm_inv_le_half_floor
#print axioms wnorm_inv_quarter
#print axioms level_recursion
#print axioms crossing_count
#print axioms crossing_sum
#print axioms pairing_identity
#print axioms pairing_identity_fun
#print axioms collision_sum
#print axioms collision_le
#print axioms series_lower
#print axioms above_algebra
#print axioms desc_unique
#print axioms dualF_const
#print axioms dualF_abs_le
#print axioms dualF_pull
#print axioms core_prod
#print axioms sub_dual_bound
#print axioms signed_weights
#print axioms shell_ratio
#print axioms core_shell_tag
#print axioms core_shell_none
#print axioms shell_tags
#print axioms shell_functional
#print axioms shell_lower
#print axioms shell_taper
#print axioms window_lower_core
#print axioms charge_budget
#print axioms sigma_lower_phi
#print axioms dual_of_sigma
#print axioms psi_pointwise
#print axioms sigma_lower_psi
#print axioms dual_abstract_psi
#print axioms wnorm_inv_dual_psi
#print axioms sixth_identity
#print axioms psi_sixth
#print axioms psi_sixth_attained
#print axioms wnorm_inv_sixth
#print axioms quarter_identity
#print axioms psi_quarter
#print axioms wnorm_inv_quarter_psi
#print axioms crossing_count_one
#print axioms crossing_sum_one
#print axioms half_level_final
