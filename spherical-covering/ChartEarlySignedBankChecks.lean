module

public import ChartEarlySignedBank
public import ChartEarlySignedAnchorChecks

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Raised
open ChartGaussian ChartGaussian.Moments ChartMiddle.Cost ChartMiddle.Regular
open ChartEarly.Sharp (knot)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem passes {j : ℕ} (hj : 1 ≤ j) (hu : j ≤ 19) : accepts j (bank j) = true := by
  interval_cases j <;> decide +kernel

def Fixed (F : Base) := ∀ j, 1 ≤ j → j ≤ 19 → ∀ (v : Fin 41 → ℕ) (p : Pattern),
  Shape v p → p.SortedGE → p.sum = 8 →
    At (bank j 41 p) (Moments.positive F (knot j).1 (knot j).2 v)

/-- One common finite ledger powers every positive, nonsingular knot. -/
theorem fixed (h : Trunk19) : Certified Fixed := by
  obtain ⟨l,hl,ht⟩ := certified h checked
  exact ⟨l,hl,fun F hf _ hj hu _ _ => positive_at (passes hj hu) (ht F hf) hj hu⟩

end SphericalCovering.ChartEarly.Signed.Raised
