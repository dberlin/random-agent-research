module

public import ChartEarlyQuarterModels
public import ChartEarlyMeanWindow

@[expose] public section
namespace SphericalCovering.ChartEarly.Quarter

def window (i : ℕ) : MeanWindow.Window :=
  ⟨edge i,edge (i+1),E i,L i,cubes i,den i,zero i,scaleLimits i,cp i,data i⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem inRange {i : ℕ} (hi : i < 6) : MeanWindow.InRange (window i) := by
  interval_cases i <;> decide +kernel

end SphericalCovering.ChartEarly.Quarter
