module

public import GuardSparse2Rows

@[expose] public section

namespace ThresholdCounting.Gcost
open Finset Counted ThresholdCounting.Guard7
open ThresholdCounting.ProjectionGuard ThresholdCounting.ProjectionGuard.GuardPanel
open ThresholdCounting.ProjectionGuard.Sparse2
noncomputable section

variable {ι D : Type} [Fintype D] [DecidableEq D] {st : State ι D}

def sparseOrient [Fintype ι] (st : State ι D) (i : ι) : Counted Bool := do
  tick (Fintype.card D * (Fintype.card ι + Fintype.card D))
  let v ← ctotal 0 fun k => cneg (st.1 i k)
  ccentre v

theorem sparseOrient_fits {s : ℕ} (hst : ∀ i k, Fits (st.1 i k) s) (i : ι) (k : D) :
    Fits ((ctotal 0 fun p => cneg (st.1 i p)).val k) s := by
  simp only [ctotal_val, cneg_val]
  exact (hst i k).neg

def sparseOrientCost (m n s G W : ℕ) :=
  n * (m+n) + (n * (chg G W + 1) + sparseScanCost n (centreReadCost n) s)

theorem sparseOrient_cost [Fintype ι] {s G W : ℕ} (hst : ∀ i k, Fits (st.1 i k) s) (hs : s ≤ G) (i : ι) :
    (sparseOrient st i).cost ≤ sparseOrientCost (Fintype.card ι) (Fintype.card D) s G W := by
  unfold sparseOrient sparseOrientCost
  refine bind_add_le _ _ le_rfl ?_
  refine bind_add_le _ _ (ctotal_cost _ _ fun k => ?_) (ccentre_cost _ (sparseOrient_fits hst i))
  exact op_le_chg ((hst i k).mono hs) Fits.zero

variable [Fintype ι] [DecidableEq ι] {L : ι → D → ℚ}

theorem multQ_eq_neg_dual (I : IndependentSet (realRows L))
    (hst : st = (gsolve L I.val.toList).val) (i : ↥I.val) : multQ I i = -st.1 i.val := by
  have ind : LinearIndependent ℚ (fun j : I.val => L j) := indep_rat I.property
  have h : DualInv L I.val st := by
    rw [hst]
    have hi := gsolve_inv I.val.toList (Finset.nodup_toList I.val)
      (by rw [Finset.toList_toFinset]; exact ind) (L := L)
    rw [Finset.toList_toFinset] at hi
    exact hi
  unfold multQ
  apply congrArg Neg.neg
  funext k
  rw [normalQ, Finset.sum_apply, h.rep i.val i.property k]
  rw [← Finset.sum_subset (Finset.subset_univ I.val) (f := fun j => st.2 i.val j * L j k)
    (fun j _ hj => by rw [h.supp i.val i.property j hj, zero_mul]),
    ← Finset.sum_coe_sort I.val (fun j => st.2 i.val j * L j k)]
  exact sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, hst, gsolve_single I.val ind]

theorem sparseOrient_val (I : IndependentSet (realRows L))
    (hst : st = (gsolve L I.val.toList).val) (i : ↥I.val) :
    (sparseOrient st i.val).val = orientationQ I i := by
  rw [sparseOrient, bind_val, bind_val, ccentre_val, orientationQ, multQ_eq_neg_dual I hst, ctotal_val]
  rfl

#print axioms multQ_eq_neg_dual
#print axioms sparseOrient_val
#print axioms sparseOrient_fits
#print axioms sparseOrient_cost

end
end ThresholdCounting.Gcost
