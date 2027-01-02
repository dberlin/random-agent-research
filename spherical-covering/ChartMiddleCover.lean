module

public import ChartMiddleBlock46
public import SphericalCovering

@[expose] public section
namespace SphericalCovering

/-- The closed parameter interval is for the original covering. The
larger interval for the displaced parameter is internal to the test. -/
theorem UnitCapCover.middle_strict {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {v : ι → E} {r : ℝ} (hc : UnitCapCover v r)
    (hd : Module.finrank ℝ E = 46) (hr : r ∈ Set.Ioo 0 (Real.pi / 2))
    (hk : capParameter 46 r ∈ Set.Icc (9:ℝ) 10) :
    regularPrice 46 (capParameter 46 r) < Fintype.card ι :=
  hc.chart_strict hd (by decide) (by decide) hr (lt_of_lt_of_le (by norm_num) hk.1)
    (ChartMiddle.Block.inputs hk)

end SphericalCovering
