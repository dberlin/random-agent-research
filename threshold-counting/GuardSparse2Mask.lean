module

public import GuardSparse2Rows

@[expose] public section

/-! Zero tests and local scopes from stored rational rows. The supplied pin
set is a mask, not the union of the supports of the selected offset rows. -/

namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype D]

def sparseDiffBits (b s m : ℕ) := b + (s + b + 1) * m + 1

theorem sparseDiff_fits [Fintype ι] [DecidableEq D] {F : ι → D → ℚ} {R : Finset ι}
    {a : ι → ℚ} {b s : ℕ} (hF : ∀ p k, Fits (F p k) b) (ha : ∀ i, Fits (a i) s)
    (j : ι) (k : D) :
    Fits ((sparseDiff F R j a).val k) (sparseDiffBits b s (Fintype.card ι)) := by
  rw [sparseDiff, bind_val, cu_val]
  exact (hF j k).sub ((Fits.sum R _ fun p => (ha p).mul (hF p k)).mono
    (Nat.mul_le_mul_left _ (card_le_univ R)))

/-- Visit one coordinate, read the stored vector at its full table cost,
and compare the rational entry with zero. -/
def sparseReadZero (v : D → ℚ) (k : D) : Counted Bool := do
  tick (Fintype.card D + 1)
  let x := v k
  (⟨decide (x = 0), opCost x 0⟩ : Counted Bool)

private theorem sparseReadZero_val (v : D → ℚ) (k : D) :
    (sparseReadZero v k).val = decide (v k = 0) := rfl

private theorem sparseReadZero_cost {v : D → ℚ} {G W : ℕ} (hv : ∀ k, Fits (v k) G) (k : D) :
    (sparseReadZero v k).cost ≤ Fintype.card D + 1 + chg G W := by
  change Fintype.card D + 1 + opCost (v k) 0 ≤ _
  exact Nat.add_le_add le_rfl (op_le_chg (hv k) Fits.zero)

def sparseZeroList (v : D → ℚ) : List D → Counted Bool
  | [] => pure true
  | k :: ks => do
    let z ← sparseReadZero v k
    if z then sparseZeroList v ks else pure false

private theorem sparseZeroList_val (v : D → ℚ) (ks : List D) :
    (sparseZeroList v ks).val = true ↔ ∀ k ∈ ks, v k = 0 := by
  induction ks with
  | nil => simp [sparseZeroList]
  | cons k ks ih => by_cases h : v k = 0 <;> simp [sparseZeroList, sparseReadZero_val, h, ih]

private theorem sparseZeroList_cost {v : D → ℚ} {G W : ℕ} (hv : ∀ k, Fits (v k) G) (ks : List D) :
    (sparseZeroList v ks).cost ≤ ks.length * (Fintype.card D + 1 + chg G W) := by
  induction ks with
  | nil => simp [sparseZeroList]
  | cons k ks ih =>
    rw [sparseZeroList, List.length_cons, Nat.succ_mul, Nat.add_comm]
    refine bind_add_le _ _ (sparseReadZero_cost hv k) ?_
    split
    · exact ih
    · exact Nat.zero_le _

def sparseZero (v : D → ℚ) : Counted Bool := sparseZeroList v univ.toList

def sparseZeroCost (n G W : ℕ) := n * (n + 1 + chg G W)

theorem sparseZero_val (v : D → ℚ) : (sparseZero v).val = decide (v = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [sparseZero, sparseZeroList_val, funext_iff]

theorem sparseZero_cost {v : D → ℚ} {G W : ℕ} (hv : ∀ k, Fits (v k) G) :
    (sparseZero v).cost ≤ sparseZeroCost (Fintype.card D) G W := by
  unfold sparseZero sparseZeroCost
  exact (sparseZeroList_cost (W := W) hv _).trans (by rw [length_toList, card_univ])

variable [DecidableEq D]

/-- Only a zero normal residual needs a mask. Store one zero flag per offset
coordinate. Filtering visits and writes a mask cell and looks up both the
pin and the flag in tables of at most `n` cells each. -/
def sparseScope (pin : Finset D) (residual diff : D → ℚ) : Counted (Finset D) := do
  let z ← sparseZero residual
  if z then
    let flags ← ctotal false (sparseReadZero diff)
    let n := Fintype.card D
    tick (n * (n + n + 2))
    pure (univ.filter fun k => k ∉ pin ∧ flags k = false)
  else pure ∅

def sparseScopeCost (n G W : ℕ) :=
  sparseZeroCost n G W + (n * (n + 1 + chg G W + 1) + n * (n + n + 2))

theorem sparseScope_val (pin : Finset D) (residual diff : D → ℚ) :
    (sparseScope pin residual diff).val =
      if residual = 0 then univ.filter fun k => k ∉ pin ∧ diff k ≠ 0 else ∅ := by
  by_cases h : residual = 0 <;> simp [sparseScope, sparseZero_val, h, sparseReadZero_val]

theorem sparseScope_cost {pin : Finset D} {residual diff : D → ℚ} {G W : ℕ}
    (hr : ∀ k, Fits (residual k) G) (hd : ∀ k, Fits (diff k) G) :
    (sparseScope pin residual diff).cost ≤ sparseScopeCost (Fintype.card D) G W := by
  unfold sparseScope sparseScopeCost
  refine bind_add_le _ _ (sparseZero_cost hr) ?_
  split
  · refine bind_add_le _ _ (ctotal_cost _ _ (sparseReadZero_cost hd)) ?_
    simp
  · exact Nat.zero_le _

variable [DecidableEq ι] {L E : ι → D → ℚ}

omit [DecidableEq D] in
/-- The Gram solution for a selected row is its unit vector. Hence even
for dense offsets, its entire difference vanishes without a membership test. -/
theorem sparseDiff_selected (I : IndependentSet (realRows L)) (j : ι) (hj : j ∈ I.val)
    (F : ι → D → ℚ) : rowDiffQ I j F = 0 := by
  let i : ↥I.val := ⟨j, hj⟩
  have he : solve L I.val (crossQ I j) = Pi.single i 1 := by
    apply gram_injective (indep_rat I.property)
    funext p
    rw [gram_apply, solve_spec (indep_rat I.property), gram_apply,
      sum_eq_single_of_mem i (mem_univ i) (fun q _ hq => by simp [hq]), Pi.single_eq_same, one_mul]
    exact dotProduct_comm (L j) (L p)
  funext k
  rw [rowDiffQ, he, sum_eq_single_of_mem i (mem_univ i) (fun q _ hq => by simp [hq])]
  simp [i]

theorem sparseScope_eq {d : ℕ} (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L)) (j : ι) {pin : Finset D} {residual diff : D → ℚ}
    (hp : pin = H.pin I) (hr : residual = residualQ I j) (hd : diff = rowDiffQ I j E) :
    (sparseScope pin residual diff).val = scopeQ H I j := by
  rw [hp, hr, hd, sparseScope_val, scopeQ]
  by_cases hj : j ∈ I.val
  · simp [hj, sparseDiff_selected I j hj E]
  · simp [hj]

#print axioms sparseDiff_fits
#print axioms sparseZero_val
#print axioms sparseZero_cost
#print axioms sparseScope_val
#print axioms sparseScope_cost
#print axioms sparseScope_eq

end
end ThresholdCounting.Gcost
