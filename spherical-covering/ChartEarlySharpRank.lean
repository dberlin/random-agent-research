module

public import ChartEarlyRaisedPanel

@[expose] public section
namespace SphericalCovering.ChartEarly.Sharp
open Real ChartGaussian ChartGaussian.Dirichlet ChartMiddle.Cost ChartMiddle.Regular

/-- Common normalization of every degree-eight pattern at the five
rank-one endpoints; the remaining pattern factor is an integer. -/
def rank : Box :=
  ⟨33473469438332870767/10^30,33473469438332870774/10^30⟩

set_option maxHeartbeats 800000 in
theorem rank_at : At rank (radial 49 (2401/16400) / ((48:ℕ).factorial:ℝ)) := by
  have h := RaisedPanel.rank_at (K := 2401/400) (by norm_num)
  rw [show ((↑(2401/400:ℚ):ℝ)/41) = 2401/16400 by norm_num] at h
  have hi : rank.lo ≤ (RaisedPanel.rank (2401/400)).lo ∧
      (RaisedPanel.rank (2401/400)).hi ≤ rank.hi := by decide +kernel
  exact ⟨(Rat.cast_le.mpr hi.1).trans h.1,h.2.trans (Rat.cast_le.mpr hi.2)⟩

end SphericalCovering.ChartEarly.Sharp
