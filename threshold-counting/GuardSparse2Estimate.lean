module

public import GuardSparse2Bank
public import GuardSparse2Vector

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
    [Fintype K] [DecidableEq K] {L E : ι → D → ℚ} {θ : ι → ℚ} {d : ℕ}
    (H : SparseDiff (realRows L) (realRows E) d)

abbrev PinWords (z : Term (realRows L)) := H.pin z.1 → Bool

variable (β : K → ι → ℚ) (τ : K → ℚ) (μ : D → Bool → ℚ) {δ : ℚ} (hδ : 0 < δ)

def sparseMass (z : Term (realRows L)) (a : PinWords H z) : Counted ℚ :=
  cprodFin (fun j : H.pin z.1 => do tick (3 * Fintype.card D + 4); pure (μ j (a j))) univ

omit [Fintype ι] [DecidableEq ι] [DecidableEq D] in
theorem sparseMass_val (z : Term (realRows L)) (a : PinWords H z) :
    (sparseMass H μ z a).val = ∏ j : H.pin z.1, μ j (a j) := by
  rw [sparseMass,cprodFin_val]
  rfl

variable (bank : SparseBank θ H)

/-- Fetch the compiled entry once for both the vector and sign. -/
def sparseMixEntry (inputs : PanelInput ι D K) (z : Term (realRows L)) (a : PinWords H z) :=
  let row := bank z.1
  makeEntry (sparseRoster L).toList.length (sparseMass H μ z a)
    (sparseWeight z.1.val row.prep.orient z.2) (sparseCall β τ μ hδ z row a inputs)

variable (o : ProductPanel.Order (Sparse2Key H))

/-- One bank can be used for all prefix laws: its entries are independent
of the distribution, including when a conditioning word has zero mass. -/
def sparseEstimate (inputs : PanelInput ι D K) : Counted ((K → Bool) → ℚ) := do
  let m ← rosterMix o (sparseMixEntry H β τ μ hδ bank inputs)
  crepair m

theorem sparseEstimate_val :
    (sparseEstimate H β τ μ hδ bank o (PanelInput.spec L E θ β τ)).val = (explicitGuard θ H).rationalLaw (L+E) β τ μ hδ := by
  have hm : (rosterMix o (sparseMixEntry H β τ μ hδ bank (PanelInput.spec L E θ β τ))).val = SignedLaw.mixture
      (fun (z : Term (realRows L)) (a : PinWords H z) => ∏ j : H.pin z.1, μ j (a j))
      (fun z _ => decide ((explicitGuard θ H).wt z.1 z.2 = -1))
      (fun z a => SignedLaw.guarded ((explicitGuard θ H).panelLaw (L+E) β τ μ hδ z a) id
        ((explicitGuard θ H).patchOK z.1) Prod.snd) := by
    rw [rosterMix_val]
    simp only [sparseMixEntry, makeEntry, bind_val, pure_val, sparseMass_val, Compiled.sign,
      sparseCall_val]
  rw [sparseEstimate,bind_val,crepair_val,hm]
  rfl

#print axioms sparseMass_val
#print axioms sparseEstimate_val
end
end ThresholdCounting.Gcost
