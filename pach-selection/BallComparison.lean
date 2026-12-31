module

public import BallSimilarity

@[expose] public section
noncomputable section
namespace PachSelection.BallSection
open ApexSection MeasureTheory Metric

/-- Weak Fejes Tóth comparison. The first simplex need not contain the
    origin. Positive volume and equality of the two volumes are used only
    for full rank and for fixing the final similarity scale. -/
theorem fejes_toth {m : ℕ} (hm : 0 < m) : FejesToth m := by
  intro v w r _ reg hv equal
  obtain ⟨z,hz,ho,hs⟩ := symmetric_replacement v hv r
  have pos := hv.trans_eq hz.symm
  obtain ⟨u,h⟩ := equal_size hm (hs.regular pos) reg pos (hz.trans equal)
  rw [capture_eq u h r] at ho
  exact ENNReal.toReal_mono ((compact w).inter_left isClosed_closedBall).measure_lt_top.ne ho

end PachSelection.BallSection
