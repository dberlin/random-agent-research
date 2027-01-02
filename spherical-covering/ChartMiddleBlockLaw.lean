module

public import ChartMiddleBlockLawSound
public import ChartMiddleBlockLawLeftQ
public import ChartMiddleBlockLawLeftN
public import ChartMiddleBlockLawRightQ
public import ChartMiddleBlockLawRightN

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block

/-- Three adjacent closed panels centered at the pilot and its two
translations by ±9/20 in K units. Both the price and every regular row
follow from stage 22; the central recurrence is reused, not replayed. -/
theorem valid : ∀ p ∈ panels, p.Good := by
  intro p hp
  simp only [panels,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact good_of_sides (by decide) (by decide +kernel) Left.sideQ Left.sideN
  · exact pilot_verified.good (by decide) pilot_ledger
  · exact good_of_sides (by decide) (by decide +kernel) Right.sideQ Right.sideN

end SphericalCovering.ChartMiddle.Block
