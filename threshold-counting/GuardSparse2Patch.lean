module

public import GuardSparse2Tables
public import GuardSparse2Panel

@[expose] public section

/-! A call consumes one stored sheet, not the full list of pin assignments.
Only the local truth table is searched on each score query. -/
namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι] [DecidableEq D]
variable {L E : ι → D → ℚ} {d b : ℕ} {θ : ι → ℚ}

def sparsePatch (R : Finset ι) (η : R → Bool) (t : ι → LocalBits D)
    (x : D → Bool) (j : ι) : Counted Bool := do
  tick (2 * Fintype.card ι + 1)
  if h : j ∈ R then pure (η ⟨j,h⟩)
  else
    let bit ← (t j).read x
    pure (bit == some true)

def sparsePatchCost (m n d : ℕ) := 2*m + 1 +
  (d*(n+1) + 2^d * (d*(2*d+3)+1))

variable {H : SparseDiff (realRows L) (realRows E) d} {p : SparsePrep ι D}

theorem sparsePatch_val (θ : ι → ℚ) (z : Term (realRows L)) (hp : Prepared H z.1 b p)
    (a : H.pin z.1 → Bool) (t : ι → LocalBits D)
    (ht : (a,t) ∈ (sparseSheets E θ z.1.val p (H.pin z.1)).val)
    (x : D → Bool) (j : ι) :
    (sparsePatch z.1.val z.2 t x j).val = (explicitGuard θ H).patchBits z a x j := by
  have he : t = (sparseSheet E θ z.1.val p (H.pin z.1) a).val :=
    (cwordTable_mem _ _ _ _).mp ht
  subst t
  change (sparsePatch z.1.val z.2 (sparseSheet E θ z.1.val p (H.pin z.1) a).val x j).val = _
  simp only [sparsePatch,bind_val,sparseSheet,ctotal_val,SparseGuard.patchBits]
  by_cases hj : j ∈ z.1.val
  · simp only [dite_eq_left hj,pure_val]
  · rw [dite_eq_right hj,dite_eq_right hj,bind_val,sparseLocal_read θ hp a j x,pure_val]
    change (some (tableQ θ H z.1 a j (restrictBits (scopeQ H z.1 j) x)) == some true) =
      tableQ θ H z.1 a j (restrictBits (scopeQ H z.1 j) x)
    cases tableQ θ H z.1 a j (restrictBits (scopeQ H z.1 j) x) <;> rfl

theorem sparsePatch_cost (z : Term (realRows L)) (hp : Prepared H z.1 b p)
    (a : H.pin z.1 → Bool) (t : ι → LocalBits D)
    (ht : (a,t) ∈ (sparseSheets E θ z.1.val p (H.pin z.1)).val)
    (x : D → Bool) (j : ι) :
    (sparsePatch z.1.val z.2 t x j).cost ≤ sparsePatchCost (Fintype.card ι) (Fintype.card D) d := by
  have he : t = (sparseSheet E θ z.1.val p (H.pin z.1) a).val :=
    (cwordTable_mem _ _ _ _).mp ht
  have hs : (t j).scope.card ≤ d := by
    rw [he,sparseSheet,ctotal_val]
    change (p.rows j).scope.card ≤ d
    rw [hp.scope]
    exact scopeQ_card z.1 j H
  have hl : (t j).entries.length = 2^(t j).scope.card := by
    rw [he,sparseSheet,ctotal_val]
    simp only [sparseLocal,bind_val,pure_val,cwordTable_length]
  rw [sparsePatch,bind_cost,tick_cost,sparsePatchCost]
  apply Nat.add_le_add_left
  split
  · rw [pure_cost]; exact Nat.zero_le _
  · rw [bind_cost,pure_cost,Nat.add_zero,LocalBits.read,bind_cost,tick_cost]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ hs) ((cwordLookup_cost _ _ _).trans ?_)
    rw [hl]
    refine Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs) ?_
    gcongr

#print axioms sparsePatch_val
#print axioms sparsePatch_cost
end
end ThresholdCounting.Gcost
