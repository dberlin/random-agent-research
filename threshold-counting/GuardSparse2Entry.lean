module

public import GuardSparse2Offset
public import GuardSparse2Mask
public import GuardSparse2Explicit

@[expose] public section

/-! One sparse table entry from the stored row coefficients and residual.
Only the dependent case builds a full word and evaluates dense offsets. -/

namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype D] [DecidableEq D]

/-- Reserve two mask scans and two word reads per coordinate, even when
pin membership settles the answer. `ctotal` charges the output writes. -/
def sparseFill (pin scope : Finset D) (a : pin → Bool) (u : scope → Bool) :
    Counted (D → Bool) :=
  ctotal false fun k => do
    tick (4 * Fintype.card D)
    pure (if h : k ∈ pin then a ⟨k,h⟩ else if h' : k ∈ scope then u ⟨k,h'⟩ else false)

def sparseFillCost (n : ℕ) := n * (4 * n + 1)

theorem sparseFill_cost (pin scope : Finset D) (a : pin → Bool) (u : scope → Bool) :
    (sparseFill pin scope a u).cost ≤ sparseFillCost (Fintype.card D) := by
  unfold sparseFill sparseFillCost
  exact ctotal_cost _ _ (fun _ => by simp)

variable [Fintype ι] [DecidableEq ι]
variable {L E : ι → D → ℚ} {θ coeff : ι → ℚ} {residual : D → ℚ} {d : ℕ}

omit [Fintype ι] in
theorem sparseFill_val (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L)) (a : H.pin I → Bool) (j : ι) (u : scopeQ H I j → Bool) :
    (sparseFill (H.pin I) (scopeQ H I j) a u).val = fillQ H I a j u := by
  rw [sparseFill, ctotal_val]
  rfl

def sparseEntry (E : ι → D → ℚ) (θ : ι → ℚ) (R : Finset ι) (j : ι)
    (coeff : ι → ℚ) (residual : D → ℚ) (pin scope : Finset D)
    (a : pin → Bool) (u : scope → Bool) : Counted Bool := do
  let z ← sparseZero residual
  if z then
    let x ← sparseFill pin scope a u
    sparseOffset E θ x R j coeff
  else ccentre residual

theorem sparseEntry_val (θ : ι → ℚ) (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L)) (a : H.pin I → Bool) (j : ι) (u : scopeQ H I j → Bool)
    (hc : ∀ i : I.val, coeff i.val = solve L I.val (crossQ I j) i)
    (hr : residual = residualQ I j) :
    (sparseEntry E θ I.val j coeff residual (H.pin I) (scopeQ H I j) a u).val =
      tableQ θ H I a j u := by
  rw [hr, sparseEntry, bind_val, sparseZero_val, tableQ, answerQ]
  by_cases hz : residualQ I j = 0
  · rw [ite_eq_left (decide_eq_true hz), ite_eq_left hz, bind_val, sparseFill_val,
      sparseOffset_val E θ _ I j hc]
  · rw [ite_eq_right (by simpa using hz), ite_eq_right hz, ccentre_val]

def sparseEntryCost (m n G W : ℕ) := sparseZeroCost n G W +
  (sparseFillCost n + sparseOffsetCost m n G W + sparseScanCost n (centreReadCost n) G)

theorem sparseEntry_cost {b s G W : ℕ} (hE : ∀ i k, Fits (E i k) b)
    (hθ : ∀ i, Fits (θ i) b) (hc : ∀ i, Fits (coeff i) s) (hr : ∀ k, Fits (residual k) G)
    (hb : 2*b ≤ G) (hg : sparseOffsetBits b s (Fintype.card ι) (Fintype.card D) ≤ G)
    (hm : Fintype.card ι ≤ W) (hn : Fintype.card D ≤ W) (R : Finset ι) (j : ι)
    (pin scope : Finset D) (a : pin → Bool) (u : scope → Bool) :
    (sparseEntry E θ R j coeff residual pin scope a u).cost ≤
      sparseEntryCost (Fintype.card ι) (Fintype.card D) G W := by
  unfold sparseEntry sparseEntryCost
  refine bind_add_le _ _ (sparseZero_cost hr) ?_
  split
  · exact le_trans (bind_add_le _ _ (sparseFill_cost pin scope a u)
      (sparseOffset_cost hE hθ hc hb hg hm hn _ j)) (Nat.le_add_right _ _)
  · exact (ccentre_cost residual hr).trans (Nat.le_add_left _ _)

#print axioms sparseFill_val
#print axioms sparseFill_cost
#print axioms sparseEntry_val
#print axioms sparseEntry_cost

end
end ThresholdCounting.Gcost
