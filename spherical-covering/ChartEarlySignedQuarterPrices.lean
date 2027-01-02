module

public import ChartEarlySignedQuarterBank
public import ChartEarlySignedPackPrice
public import ChartEarlyQuarterData

@[expose] public section
namespace SphericalCovering.ChartEarly.Signed.Quarter

def sheet (i : ℕ) : Family.Sheet :=
  ⟨ChartEarly.Quarter.row i,ChartEarly.Quarter.zero i,ChartEarly.Quarter.den i⟩

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

private theorem test0 : pack.priced (sheet 0) = true := by decide +kernel
private theorem test1 : pack.priced (sheet 1) = true := by decide +kernel
private theorem test2 : pack.priced (sheet 2) = true := by decide +kernel
private theorem test3 : pack.priced (sheet 3) = true := by decide +kernel
private theorem test4 : pack.priced (sheet 4) = true := by decide +kernel
private theorem test5 : pack.priced (sheet 5) = true := by decide +kernel

theorem prices (i : ℕ) (hi : i < 6) : pack.priced (sheet i) = true := by
  interval_cases i
  · exact test0
  · exact test1
  · exact test2
  · exact test3
  · exact test4
  · exact test5

end SphericalCovering.ChartEarly.Signed.Quarter
