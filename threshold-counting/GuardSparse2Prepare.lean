module

public import GuardSparse2Cache
public import GuardSparse2Orient
public import GuardSparse2Entry

@[expose] public section

/-! One Gram solve per independent set, shared across every row and pin word.
The pin is supplied as allowed by the sparse-difference hypothesis. -/
namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype D] [Fintype ι] [DecidableEq ι] [DecidableEq D]
variable {L E : ι → D → ℚ} {d b : ℕ}

structure SparsePrep (ι D : Type) where
  orient : ι → Bool
  rows : ι → SparseCache ι D

def sparsePrepare (L E : ι → D → ℚ) (R : Finset ι) (pin : Finset D) : Counted (SparsePrep ι D) := do
  tick R.card
  let st ← gsolve L R.toList
  let o ← ctotal false (sparseOrient st)
  let c ← ctotal (⟨0,0,∅⟩ : SparseCache ι D) (sparseCache L E R st pin)
  pure ⟨o,c⟩

def sparseWidth (b m n : ℕ) :=
  let s := solveBits b m n
  max (gvBits b m n) (max (sparseCacheBits b s m n)
    (sparseOffsetBits b (sparseCoeffBits b s m n) m n))

def sparsePrepareCost (b m n : ℕ) :=
  let G := sparseWidth b m n
  let W := m+n
  m + (m * stepBits b m n + (m * (sparseOrientCost m n (gvBits b m n) G W + 1) +
    m * (sparseCacheCost m n G W + 1)))

/-- Contract for the cached data. The coefficients need agree with the
Gram solution only at the selected rows. -/
structure Prepared (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L)) (b : ℕ) (p : SparsePrep ι D) : Prop where
  orient : ∀ i : I.val, p.orient i.val = orientationQ I i
  scope : ∀ j, (p.rows j).scope = scopeQ H I j
  coeff : ∀ j (i : I.val), (p.rows j).coeff i.val = solve L I.val (crossQ I j) i
  residual : ∀ j, (p.rows j).residual = residualQ I j
  bits : ∀ j i, Fits ((p.rows j).coeff i) (sparseCoeffBits b
    (solveBits b (Fintype.card ι) (Fintype.card D)) (Fintype.card ι) (Fintype.card D))
  residualBits : ∀ j k, Fits ((p.rows j).residual k) (sparseWidth b (Fintype.card ι) (Fintype.card D))

theorem sparsePrepare_spec (H : SparseDiff (realRows L) (realRows E) d)
    (I : IndependentSet (realRows L)) (hL : ∀ i k, Fits (L i k) b) (hE : ∀ i k, Fits (E i k) b) :
    let p := sparsePrepare L E I.val (H.pin I)
    Prepared H I b p.val ∧ p.cost ≤ sparsePrepareCost b (Fintype.card ι) (Fintype.card D) := by
  let m := Fintype.card ι
  let n := Fintype.card D
  let G := sparseWidth b m n
  have hi : LinearIndependent ℚ (fun j : ↥I.val.toList.toFinset => L j.val) := by
    rw [toList_toFinset]
    exact indep_rat I.property
  have hn := nodup_toList I.val
  have hf := gsolve_fits I.val.toList hn hi hL
  have hg : sparseCacheBits b (solveBits b m n) m n ≤ G :=
    le_trans (le_max_left ..) (le_max_right ..)
  have hd : sparseDiffBits b (sparseCoeffBits b (solveBits b m n) m n) m ≤ G :=
    le_trans (le_trans (le_max_right ..) (le_max_right ..)) hg
  constructor
  · simp only [sparsePrepare,bind_val,pure_val,ctotal_val]
    exact ⟨sparseOrient_val I rfl,fun j => sparseCache_scope_val H I j rfl,
      fun j => sparseCache_coeff_val I j, fun j => sparseCache_residual_val I j,
      sparseCache_coeff_fits hL hf.1,fun j k => (sparseCache_residual_fits hL hf.1 j k).mono hd⟩
  · have hcard : I.val.card ≤ m := card_le_univ _
    have hs := gsolve_cost hL I.val.toList hn hi
    rw [length_toList] at hs
    unfold sparsePrepare sparsePrepareCost
    refine bind_add_le _ _ (by rw [tick_cost]; exact hcard) ?_
    refine bind_add_le _ _ (hs.trans (Nat.mul_le_mul_right _ hcard)) ?_
    refine bind_add_le _ _ (ctotal_cost _ _ (sparseOrient_cost hf.2 (le_max_left ..))) ?_
    rw [bind_cost,pure_cost,Nat.add_zero]
    exact ctotal_cost _ _ (sparseCache_cost hL hE hf.1 hg (Nat.le_add_right m n) (Nat.le_add_left n m))

#print axioms sparsePrepare_spec
end
end ThresholdCounting.Gcost
