module

public import GcostPanel
public import GuardSparse2Patch
public import GuardSparse2Weight

@[expose] public section

namespace ThresholdCounting.Gcost
open ProjectionGuard ProjectionGuard.GuardPanel ProjectionGuard.Gcost

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 100000

variable {T b m n d r : ℕ}

private lemma sparseWidth_poly (ht : 2 ≤ T) (hb : b ≤ T) (hm : m ≤ T) (hn : n ≤ T) :
    sparseWidth b m n ≤ T^50 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hb
  have := pw_of_le hm
  have := pw_of_le hn
  simp only [sparseWidth, sparseCacheBits, sparseOffsetBits, sparseCoeffBits,
    sparseDiffBits, sparseOffBits, crossBits, gvBits, solveBits, max_le_iff]
  repeat' constructor
  all_goals exact Pw.bound1 T _ ht (by decide)

private lemma sparseCharge_poly (ht : 2 ≤ T) (hb : b ≤ T) (hm : m ≤ T) (hn : n ≤ T) :
    chg (sparseWidth b m n) (m+n) ≤ T^120 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hm
  have := pw_of_le hn
  have := pw_of_pow (sparseWidth_poly ht hb hm hn)
  unfold chg
  exact Pw.bound1 T _ ht (by decide)

lemma sparsePrepareCost_poly (ht : 2 ≤ T) (hb : b ≤ T) (hm : m ≤ T) (hn : n ≤ T) :
    sparsePrepareCost b m n ≤ T^5000 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hm
  have := pw_of_le hn
  have := pw_of_pow (solver_poly ht hm hn hb).1
  have := pw_of_pow (sparseCharge_poly ht hb hm hn)
  have hgv : gvBits b m n ≤ sparseWidth b m n := le_max_left _ _
  have := pw_of_pow (hgv.trans (sparseWidth_poly ht hb hm hn))
  simp only [sparsePrepareCost, sparseOrientCost, sparseScanCost, centreReadCost, sparseIndexCost,
    sparseCacheCost, sparseCoeffCost, sparseDiffCost, sparseScopeCost, sparseZeroCost]
  exact Pw.bound1 T _ ht (by decide)

lemma sparseSheetsCost_poly (ht : 2 ≤ T) (hb : b ≤ T) (hm : m ≤ T) (hn : n ≤ T)
    (hd : 2^d ≤ T) : sparseSheetsCost b m n d r ≤ 2^(d*r) * T^5000 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hm
  have := pw_of_le hn
  have := pw_of_le hd
  have := pw_of_pow (sparseWidth_poly ht hb hm hn)
  have := pw_of_pow (sparseCharge_poly ht hb hm hn)
  unfold sparseSheetsCost
  apply Nat.mul_le_mul_left
  unfold sparseLocalCost sparseEntryCost sparseZeroCost sparseFillCost sparseOffsetCost
    sparseOffsetConstCost sparseOffCost sparseScanCost sparseOffsetReadCost centreReadCost sparseIndexCost
  exact Pw.bound1 T _ ht (by decide)

lemma sparsePatchCost_poly (ht : 2 ≤ T) (hm : m ≤ T) (hn : n ≤ T) (hd : 2^d ≤ T) :
    sparsePatchCost m n d ≤ T^10 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hm
  have := pw_of_le hn
  have := pw_of_le hd
  have := pw_of_le (Nat.lt_two_pow_self.le.trans hd)
  unfold sparsePatchCost
  exact Pw.bound1 T _ ht (by decide)

lemma sparseWeightCost_poly (ht : 2 ≤ T) (hm : m ≤ T) : sparseWeightCost m ≤ T^10 := by
  have : Fact (2 ≤ T) := ⟨ht⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have := pw_of_le hm
  unfold sparseWeightCost
  exact Pw.bound1 T _ ht (by decide)

#print axioms sparsePrepareCost_poly
#print axioms sparseSheetsCost_poly
#print axioms sparsePatchCost_poly
#print axioms sparseWeightCost_poly

end ThresholdCounting.Gcost
