module

public import ChartHighAnchorChain
public import ChartEarlySignedWide
public import ChartEarlySignedQuarter
public import ChartTableCover
public import ChartWindowProof.Tail101

@[expose] public section
namespace SphericalCovering

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ}

private theorem trunk : ChartEarly.Signed.Raised.Trunk19 := by
  refine ⟨_,ChartHighAnchor.stage19,?_⟩
  decide +kernel

/-- The two groups of signed windows meet at 25/4, starting at the
upper endpoint of the calibrated range. -/
theorem UnitCapCover.opening_strict (hc : UnitCapCover v r)
    (hd : Module.finrank ℝ E = 41) (hr : r ∈ Set.Ioo 0 (Real.pi / 2))
    (hk : capParameter 41 r ∈ Set.Icc (2401/400:ℝ) (13/2)) :
    regularPrice 41 (capParameter 41 r) < Fintype.card ι := by
  apply hc.chart_strict hd (by decide) (by decide) hr (lt_of_lt_of_le (by norm_num) hk.1)
  rcases le_total (capParameter 41 r) (25/4) with h|h
  · exact ChartEarly.Signed.Family.through625 trunk ⟨hk.1,h⟩
  · exact ChartEarly.Signed.Family.through650 trunk ⟨h,hk.2⟩

/-- Two anchors from the same certified chain cover all the full and
clipped panels through the exterior boundary at 34.34. -/
theorem ChartHighAnchor.table : ChartPartition.Table 101 :=
  ChartWindowProof.table101 ChartHighAnchor.checked ChartHighAnchor.stage21 ChartHighAnchor.stage9

theorem UnitCapCover.window_strict (hc : UnitCapCover v r)
    (hd : Module.finrank ℝ E = 101) (hr : r ∈ Set.Ioo 0 (Real.pi / 2))
    (hk : 18 ≤ capParameter 101 r) :
    regularPrice 101 (capParameter 101 r) < Fintype.card ι :=
  hc.strict_of_high_table hd (by decide) (by decide) hr ChartHighAnchor.table
    (by simpa only [show highStart 101 = 18 by decide, Nat.cast_ofNat] using hk)

end SphericalCovering
