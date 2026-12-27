module

public import Basic
public import Laplace
public import Compression
public import Band
public import PfaffianCount
public import Orbit
public import Upper
public import Concentration
public import Count
public import Pfaffian
public import Entropy
public import CutDef
public import Rank
public import Scan
public import BandRank
public import PfUpper
public import Sharp
public import PfShift
public import PfDefs
public import PfRim
public import PfStrips
public import Border
public import PfCountStmt
public import PfCount
public import PfLower
public import PfExact
public import PfBorder
public import DetExtras
public import SmallCorner
public import SmallBlocks

@[expose] public section

/-!
# Headline theorems and axiom check

Determinant:
* `DetOrbit.main_theorem`, `DetOrbit.main_theta` (Theorem `th:main`), `DetOrbit.sharp`
  (Theorem `th:sharp`), `DetOrbit.elementary_bound` (Theorem `th:elementary`),
  `DetOrbit.exists_roabp_det_rowOrder` (Proposition `pr:upper`), `DetOrbit.B_ge` (Lemma `le:count`),
  `DetOrbit.border` (Theorem `th:border`, under the cited hypothesis `GrassmannElimination`),
  `DetOrbit.rows_rank_eq` (Proposition `pr:rows`), `DetOrbit.slice_bound` (Proposition `pr:slice`),
  `DetOrbit.small_exact`, `DetOrbit.small_bound` (Proposition `pr:small` for `2 ≤ d ≤ 6`),
  `DetOrbit.small_exact_7`, `DetOrbit.small_bound_7` (the same proposition for `d = 7`).

Pfaffian (Theorem `th:pf`): the lower bounds of `PfLower.lean` take the three counting
statements of `PfCountStmt.lean` as hypotheses; they are discharged here by `PfCount.lean`.

Every theorem printed below depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace DetOrbit

universe u

/-- Theorem `th:pf` (A), lower bound at the half cut: `R ≥ c β_n` for spaces of dimension
`⌊N/2⌋` (and `N - ⌊N/2⌋`). -/
theorem pf_A_half_cut_lower :
    type_of% (@pf_half_cut_lower_dims.{u} mixedBound_holds sparseBound_holds denseBound_holds) :=
  pf_half_cut_lower_dims mixedBound_holds sparseBound_holds denseBound_holds

/-- Theorem `th:pf` (A), `max_j m(j, N - j) ≥ c β_n`. -/
theorem pf_A_max_cut_lower :
    type_of% (@pf_max_cut_lower.{u} mixedBound_holds sparseBound_holds denseBound_holds) :=
  pf_max_cut_lower mixedBound_holds sparseBound_holds denseBound_holds

/-- Theorem `th:pf` (B), lower bound: every nested system on `J₃ = {q, h, N - q}` has a cut of
rank `≥ c φ^n/√n` (the nested-cut argument). -/
theorem pf_B_three_cuts_lower :
    type_of% (@pf_three_cuts_lower.{u} mixedBound_holds sparseBound_holds denseBound_holds) :=
  pf_three_cuts_lower mixedBound_holds sparseBound_holds denseBound_holds

/-- Theorem `th:pf` (B), lower bound for nested systems on all indices. -/
theorem pf_B_all_cuts_lower :
    type_of% (@pf_all_cuts_lower.{u} mixedBound_holds sparseBound_holds denseBound_holds) :=
  pf_all_cuts_lower mixedBound_holds sparseBound_holds denseBound_holds

/-- Theorem `th:pf` (B) for every polynomial whose top homogeneous component is `Pf_n`. -/
theorem pf_B_three_cuts_lower_top :
    type_of% (@pf_three_cuts_lower_top.{u} mixedBound_holds sparseBound_holds denseBound_holds) :=
  pf_three_cuts_lower_top mixedBound_holds sparseBound_holds denseBound_holds

/-- Theorem `th:pf` (C), width lower bound for every polynomial whose top homogeneous component is
`Pf_n`, any field, any padding, any affine frame. -/
theorem pf_C_width_lower_top :
    type_of% (@pf_width_lower_top.{u} mixedBound_holds sparseBound_holds denseBound_holds) :=
  pf_width_lower_top mixedBound_holds sparseBound_holds denseBound_holds

/-- **Theorem `th:pf` (C)**: the least ROABP width over affine orbits, orders and paddings of
`Pf_n` is `Θ(φ^n/√n)`, with absolute constants. -/
theorem pf_C_width_theta :
    type_of% (@pf_width_theta.{u} mixedBound_holds sparseBound_holds denseBound_holds) :=
  pf_width_theta mixedBound_holds sparseBound_holds denseBound_holds

end DetOrbit

-- Determinant
#print axioms DetOrbit.main_theorem
#print axioms DetOrbit.main_theta
#print axioms DetOrbit.sharp
#print axioms DetOrbit.sharp_bound
#print axioms DetOrbit.exists_nw
#print axioms DetOrbit.cutLE_rowMove
#print axioms DetOrbit.cutLE_lead
#print axioms DetOrbit.B_le_of_cutLE_NW
#print axioms DetOrbit.B_ge
#print axioms DetOrbit.elementary_bound
#print axioms DetOrbit.choose_le_of_cutRankLE
#print axioms DetOrbit.exists_compress
#print axioms DetOrbit.exists_roabp_det_rowOrder
#print axioms DetOrbit.exists_cut_pair
#print axioms DetOrbit.exists_nested_cuts
#print axioms DetOrbit.exists_testMinor_of_not_sep
#print axioms DetOrbit.sep_map_eval_zero
#print axioms DetOrbit.CutLE.map_toLin'
#print axioms DetOrbit.isZeroSet_sep
#print axioms DetOrbit.border
#print axioms DetOrbit.laplace_rank_eq
#print axioms DetOrbit.rows_rank_eq
#print axioms DetOrbit.slice_bound
#print axioms DetOrbit.small_identity
#print axioms DetOrbit.Block.Matching.entry
#print axioms DetOrbit.Block.Matching.covers
#print axioms DetOrbit.small_exact
#print axioms DetOrbit.small_bound
#print axioms DetOrbit.small_cert_7
#print axioms DetOrbit.small_lower_7
#print axioms DetOrbit.small_upper_7
#print axioms DetOrbit.small_exact_7
#print axioms DetOrbit.small_bound_7
-- Pfaffian
#print axioms DetOrbit.pfaff_transvection
#print axioms DetOrbit.sign_listing_eq
#print axioms DetOrbit.pfshift_nested
#print axioms DetOrbit.card_le_of_admissible
#print axioms DetOrbit.strips_a
#print axioms DetOrbit.strips_b
#print axioms DetOrbit.mixedBound_holds
#print axioms DetOrbit.sparseBound_holds
#print axioms DetOrbit.denseBound_holds
#print axioms DetOrbit.pfexact_upper
#print axioms DetOrbit.pfexact_lower
#print axioms DetOrbit.prescribed_cut_upper_algClosed
#print axioms DetOrbit.half_cut_upper_algClosed
#print axioms DetOrbit.pf_A_half_cut_lower
#print axioms DetOrbit.pf_A_max_cut_lower
#print axioms DetOrbit.pf_B_three_cuts_lower
#print axioms DetOrbit.pf_B_all_cuts_lower
#print axioms DetOrbit.pf_B_three_cuts_lower_top
#print axioms DetOrbit.pf_nested_upper
#print axioms DetOrbit.pf_C_width_lower_top
#print axioms DetOrbit.pf_C_width_theta
#print axioms DetOrbit.exists_roabp_pf_upper
#print axioms DetOrbit.pf_border_lower
#print axioms DetOrbit.pf_border_upper
#print axioms DetOrbit.pf_border_theta
