module

public import GcostMainEst
public import GcostEntries

@[expose] public section

/-!
# Axiom audit for the GCOSTB results

Every result of the clocked solver, the clocked sign reading, the clocked
patched answers and the clocked estimator pieces is checked here to depend only
on Lean's three standard axioms.
-/

namespace ThresholdCounting.Gcost

#print axioms solve_single_fits
#print axioms solve_single_ratio
#print axioms gstep_val
#print axioms gsolve_val
#print axioms gsolve_single
#print axioms gsolve_fits
#print axioms gstep_cost
#print axioms gsolve_cost
#print axioms csign_polySign
#print axioms csign_cost
#print axioms corient_val
#print axioms corient_cost
#print axioms cans_val
#print axioms cans_ansX
#print axioms cans_cost
#print axioms cpatch_val
#print axioms cpatch_cost
#print axioms crepair_val
#print axioms crepair_cost
#print axioms rosterMix_val
#print axioms rosterMix_bound
#print axioms guarded_hist
#print axioms cguardHist_val
#print axioms cguardHist_cost

/-! ### Nonvacuity

The hypotheses of the solver bounds are satisfiable with a nonempty independent
set: one row of ones in one coordinate. -/

example : (gsolve ((fun _ _ => 1 : Fin 1 → Fin 1 → ℚ)) ([0] : List (Fin 1))).cost ≤
    ([0] : List (Fin 1)).length *
      stepBits 0 (Fintype.card (Fin 1)) (Fintype.card (Fin 1)) := by
  refine gsolve_cost (b := 0) (fun _ _ => Fits.one) _ (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have h0 := congrFun hsum 0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0
  rwa [Finset.sum_eq_single i
    (fun b _ hb => absurd (Subtype.ext (Subsingleton.elim b.val i.val)) hb)
    (fun h => absurd (Finset.mem_univ i) h)] at h0

end ThresholdCounting.Gcost
