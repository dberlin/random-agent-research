module

public import GuardSparse2Compiled
public import GuardSparse2Exec
public import GcostFinalEst

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Sparse2 ProjectionGuard.Gcost
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {ι D K : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] {L E : ι → D → ℚ} {θ : ι → ℚ} {d : ℕ}
    {H : SparseDiff (realRows L) (realRows E) d}
    (β : K → ι → ℚ) (τ : K → ℚ) (μ : D → Bool → ℚ) {δ : ℚ} (hδ : 0 < δ)
    (z : Term (realRows L)) (c : Compiled θ H z.1) (a : H.pin z.1 → Bool)

lemma sparsePatch_pos (m n d : ℕ) : 1 ≤ sparsePatchCost m n d := by
  unfold sparsePatchCost
  omega

/-- An entry of the previously compiled mask table. -/
abbrev SheetAt := {t : ι → LocalBits D //
  (a,t) ∈ (sparseSheets E θ z.1.val c.prep (H.pin z.1)).val}

variable (t : SheetAt z c a)

/-- Scope projection of the sheet returned by the charged lookup. -/
theorem sheetScopes : (fun i => (t.val i).scope) = (explicitGuard θ H).scope z.1 := by
  have he : t.val = (sparseSheet E θ z.1.val c.prep (H.pin z.1) a).val :=
    (cwordTable_mem _ _ _ _).mp t.property
  funext i
  simp only [he, sparseSheet, ctotal_val]
  exact c.valid.scope i

def sparsePanel (inputs : PanelInput ι D K) :=
  Sparse2Exec.cguard (explicitGuard θ H) inputs.matrix β τ μ hδ z a
    (sparsePatch z.1.val z.2 t.val) (sparsePatch_val θ z c.valid a _ t.property)
    (sparsePatch_pos _ _ d) (Nat.le_max_left (Fintype.card D) (Fintype.card ι))
    (Nat.le_max_right ..) (sparsePatch_cost z c.valid a _ t.property)
    (fun i => (t.val i).scope) (sheetScopes z c a t)
    (widths z.1.val inputs.lower inputs.upper)

def sparseVector (inputs : PanelInput ι D K) : Counted ((K → Bool) → ℚ) := do
  (sparsePanel β τ μ hδ z c a t inputs).readout fun _ r => do
    ctotal 0 fun y => cgHist (fun j => decode (r.2 j))
      (cokA z (fun i => c.prep.orient i.val)) Prod.snd y

theorem sparseVector_val :
    (sparseVector β τ μ hδ z c a t (PanelInput.spec L E θ β τ)).val =
      SignedLaw.guarded ((explicitGuard θ H).panelLaw (L+E) β τ μ hδ z a) id
        ((explicitGuard θ H).patchOK z.1) Prod.snd := by
  have ho : (fun i : z.1.val => c.prep.orient i.val) =
      (fun i : z.1.val => (explicitGuard θ H).orientAt z.1 i.val) :=
    funext fun i => sparseWeight_orientation θ H z.1 _ c.valid.orient i i.property
  have hv : (fun v => ∑ j, if decode ((sparsePanel β τ μ hδ z c a t (PanelInput.spec L E θ β τ)).val.2 j) = v then
      ((CScore.ecount (panelOrder D) (panelOrder (Label z.1.val K))
        (panelBits (L+E) β τ θ z.1.val) hδ : ℕ) : ℚ)⁻¹ else 0) =
      (explicitGuard θ H).panelLaw (L+E) β τ μ hδ z a :=
    funext (Sparse2Exec.cguard_panelLaw (explicitGuard θ H) (L+E) β τ μ hδ z a
      (sparsePatch z.1.val z.2 t.val) (sparsePatch_val θ z c.valid a _ t.property)
      (sparsePatch_pos _ _ d) (Nat.le_max_left (Fintype.card D) (Fintype.card ι))
      (Nat.le_max_right ..) (sparsePatch_cost z c.valid a _ t.property)
      (fun i => (t.val i).scope) (sheetScopes z c a t))
  funext y
  rw [sparseVector,SizedRun.readout_eq,bind_val,ctotal_val,ho,← hv]
  let o := fun j => decode ((sparsePanel β τ μ hδ z c a t (PanelInput.spec L E θ β τ)).val.2 j)
  refine Eq.trans ?_ (guarded_hist o ((explicitGuard θ H).patchOK z.1) Prod.snd y).symm
  exact cgHist_val o _ (fun _ => rfl) Prod.snd y

/-- Fetch the sheet once per conditional estimate, not once per sign query. -/
def sparseCall (inputs : PanelInput ι D K) : Counted ((K → Bool) → ℚ) := do
  let u ← c.fetch a
  -- Copy each summand scope from the fetched rows and expand the two width lists.
  tick ((Fintype.card ι + Fintype.card D + Fintype.card K + 1)^4)
  sparseVector β τ μ hδ z c a u inputs

theorem sparseCall_val :
    (sparseCall β τ μ hδ z c a (PanelInput.spec L E θ β τ)).val =
      SignedLaw.guarded ((explicitGuard θ H).panelLaw (L+E) β τ μ hδ z a) id
        ((explicitGuard θ H).patchOK z.1) Prod.snd :=
  sparseVector_val β τ μ hδ z c a _

#print axioms sheetScopes
#print axioms sparseVector_val
#print axioms sparseCall_val
end
end ThresholdCounting.Gcost
