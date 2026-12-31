module

public import GuardSparse2Estimate
public import GuardSparse2SetupBound
public import GcostList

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
    [Fintype K] [DecidableEq K] {d : ℕ} (L E : ι → D → ℚ) (θ : ι → ℚ)
    (β : K → ι → ℚ) (τ : K → ℚ) (H : SparseDiff (realRows L) (realRows E) d)
    (μ : D → Bool → ℚ) {ξ : ℚ}

def sparseRun (hx : 0 < ξ) : PrefixRun D (K → Bool) := fun s x => do
  let p ← cprepare L E θ β τ H hx
  let bank ← sparseBank θ H
  sparseEstimate H β τ (GuardList.fixed μ s x) p.1.property bank p.2.1 p.2.2

lemma sparseRun_val (hx : 0 < ξ) (s : Finset D) (x : D → Bool) :
    (sparseRun L E θ β τ H μ hx s x).val =
      (explicitGuard θ H).rationalLaw (L+E) β τ (GuardList.fixed μ s x)
        (perCall_pos (realRows L) hx) := by
  simp only [sparseRun, bind_val, cprepare_val, sparseEstimate_val]

def sparseChoose (n : ℕ) (hx : 0 < ξ) : PrefixRun D (K → Bool) := fun s x => do
  let b ← enumTest n d
  if b then cexact L E θ β τ μ s x else sparseRun L E θ β τ H μ hx s x

#print axioms sparseRun_val
end
end ThresholdCounting.Gcost
