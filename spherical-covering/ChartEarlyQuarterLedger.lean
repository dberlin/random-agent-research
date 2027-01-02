module

public import ChartEarlyQuarterChecks0
public import ChartEarlyQuarterChecks1
public import ChartEarlyQuarterChecks2
public import ChartEarlyQuarterChecks3
public import ChartEarlyQuarterChecks4
public import ChartEarlyQuarterChecks5

@[expose] public section
namespace SphericalCovering.ChartEarly.Quarter
open ChartGaussian ChartGaussian.Moments ChartMiddle ChartMiddle.Cost
open ChartGaussian.Inversion ChartGaussian.TestData

variable {i : ℕ} {u : ℝ}

theorem accepted (hi : i < 6) : MeanWindow.Accepted (window i) := by
  interval_cases i
  · exact checks0
  · exact checks1
  · exact checks2
  · exact checks3
  · exact checks4
  · exact checks5

theorem zero_at (hi : i < 6) (hu : u ∈ Set.Icc (edge i:ℝ) (edge (i+1):ℝ)) :
    Certified (fun F => Regular.At (den i) (F (1-off 41 u) (off 41 u) 41 false) ∧
      ∀ (v : Fin 41 → ℕ) (p : Pattern), Regular.Shape v p → p.SortedGE → p.sum = 8 →
        Regular.At (zero i p) (Moments.positive F (1-off 41 u) (off 41 u) v)) :=
  (accepted hi).zero_at (inRange hi) hu

theorem ledger_checks (hi : i < 6) (hu : u ∈ Set.Icc (edge i:ℝ) (edge (i+1):ℝ)) (w : Fin 4 ↪ Fin 41) :
    Certified (fun F => RegularChecks F (((row i).choice w).input 6 (row i).δ) u) :=
  (accepted hi).ledger_checks (inRange hi) hu w

end SphericalCovering.ChartEarly.Quarter
