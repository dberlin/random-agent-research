import Basic
import Laplace
import Compression
import Band
import PfaffianCount
import Orbit
import Upper

/-!
# Axiom check

Each theorem cited in the Formalization section of the paper depends only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound`.

The two headline statements are `DetOrbit.elementary_bound` (Theorem `th:elementary`) and
`DetOrbit.exists_roabp_det_rowOrder` (Proposition `pr:upper`).
-/

#print axioms DetOrbit.Sep.card_le_of_testMinor
#print axioms DetOrbit.Roabp.sep_cut
#print axioms DetOrbit.Roabp.card_le_width_of_testMinor
#print axioms DetOrbit.choose_le_of_sep_det_sumMat
#print axioms DetOrbit.choose_le_width_det_sumMat
#print axioms DetOrbit.exists_compress_one
#print axioms DetOrbit.exists_compress
#print axioms DetOrbit.mem_of_band
#print axioms DetOrbit.two_pow_le_B
#print axioms DetOrbit.B_le_choose
#print axioms DetOrbit.bandPair_cells_mem
#print axioms DetOrbit.card_states
#print axioms DetOrbit.choose_le_D
#print axioms DetOrbit.D_le_two_pow
#print axioms DetOrbit.D_ten
#print axioms DetOrbit.disjoint_eq_sum_downset
#print axioms DetOrbit.dense_iff
#print axioms DetOrbit.Sep.aeval
#print axioms DetOrbit.choose_le_of_cutRankLE
#print axioms DetOrbit.exists_prefix_finrank
#print axioms DetOrbit.choose_le_width_detAff
#print axioms DetOrbit.elementary_bound
#print axioms DetOrbit.Roabp.exists_of_supported
#print axioms DetOrbit.rowMinor_eq_det
#print axioms DetOrbit.rowMinor_univ
#print axioms DetOrbit.exists_roabp_det_rowOrder
