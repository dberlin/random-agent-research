module

public import GuardSparse2Mix
public import GuardSparse2SetupBound
public import GuardSparse2BankBound

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Sparse2 ProjectionGuard.Gcost
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {L E : ι → D → ℚ} {θ : ι → ℚ} {d T : ℕ}
    {β : K → ι → ℚ} {τ : K → ℚ} {μ : D → Bool → ℚ} {ε ξ : ℚ}

lemma sparseRun_bound (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (H : SparseDiff (realRows L) (realRows E) d) (hd : 2^d ≤ T) (hx : 0 < ξ) :
    EstimateBound (sparseRun L E θ β τ H μ hx) (runSize T d) := by
  have he (s : Finset D) (x : D → Bool) := sparseEstimate_bound h p H hd hx
    (ν := GuardList.fixed μ s x) (pin_scalar h.two h.weights s (restrictBits s x))
    (sparseBank θ H).val (sparseKeyOrder H)
  have ht := pow_ge (h.two.trans (height_ge d h.two)) (show 0 < 40 by decide)
  have hh : height T d ≤ (height T d)^40 := Nat.le_self_pow (by decide) _
  constructor
  · intro s x
    simp only [sparseRun, bind_cost, cprepare_val]
    refine (Nat.add_le_add ((cprepare_cost h p H hx).trans hh)
      (Nat.add_le_add ((sparseBank_bound h H hd).trans hh) (he s x).1)).trans ?_
    have : Fact (2 ≤ (height T d)^40) := ⟨ht⟩
    have : Fact (1 ≤ 1) := ⟨le_rfl⟩
    have := pw_of_le (le_refl ((height T d)^40))
    rw [← Nat.add_assoc]
    exact Pw.bound1 _ _ ht (by decide)
  · intro s x o
    simp only [sparseRun, bind_val, cprepare_val]
    exact ((he s x).2 o).mono (Nat.pow_le_pow_right (by omega) (by decide))

/-- The exact branch uses only the coordinate count. In the other branch
`2^d ≤ n ≤ T`, which pays for the complete local word tables. -/
lemma sparseChoose_bound (h : Budget L E θ β τ μ ε T) (p : Precision L ξ T)
    (H : SparseDiff (realRows L) (realRows E) d) {n : ℕ} (hv : Fintype.card D ≤ n)
    (hn : n ≤ T) (hx : 0 < ξ) :
    EstimateBound (sparseChoose L E θ β τ H μ n hx) ((runSize T d)^2) := by
  let U := runSize T d
  have hu := h.two.trans (le_size d h.two)
  have hsum : U + U ≤ U^2 := by unfold U; nlinarith
  have hl : U ≤ U^2 := Nat.le_self_pow (by decide) _
  constructor
  · intro s x
    refine (bind_add_le _ _ (enumTest_cost h.two hn d) ?_).trans hsum
    rw [enumTest_val]
    by_cases e : n < 2^d
    · rw [ite_eq_left (decide_eq_true e)]
      exact ((cexact_bound h (hv.trans e.le)).cost s x).trans (size_dominates _ h.two (by decide))
    · rw [ite_eq_right (by simpa only [decide_eq_true_eq] using e)]
      exact (sparseRun_bound h p H ((le_of_not_gt e).trans hn) hx).cost s x
  · intro s x y
    simp only [sparseChoose,bind_val,enumTest_val,decide_eq_true_eq]
    split
    next e =>
      exact ((cexact_bound h (hv.trans e.le)).fits s x y).mono
        ((size_dominates d h.two (by decide)).trans hl)
    next e => exact ((sparseRun_bound h p H ((le_of_not_gt e).trans hn) hx).fits s x y).mono hl

#print axioms sparseRun_bound
#print axioms sparseChoose_bound
end
end ThresholdCounting.Gcost
