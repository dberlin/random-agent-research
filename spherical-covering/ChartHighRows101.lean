module

public import ChartHighRowsBand
public import ChartHighRowsChecks
public import ChartHighQuotientPrice
public import ChartHighFrameCell

@[expose] public section
noncomputable section
namespace SphericalCovering
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.JetBall

def ChartHighAnchor.ofChain (h : Chain 101 (panel 365 74 (43/250) ChartHighAnchor.starts)) :
    PricePath 101 74 (43/250) := ⟨ChartHighAnchor.starts,101,⟨le_rfl,rfl⟩,h⟩

namespace ChartHighRows
open ChartShared
open ChartHighFrame101 (costs)

lemma initial_rows (h : Inputs) (j : ℕ) (hj : j < 80) :
    Rows 101 18 18.46 0.0005 costs (edge 0) (edge (j+1)) := by
  induction j with
  | zero => exact one h (budget hj)
  | succ j ih => exact .split (ih (by omega)) (one h (budget hj))

/-- Only the common regular-moment ledger remains: none of the signed
costs, roots, interpolation coefficients or row edges is assumed. -/
theorem rows (h : Inputs) :
    Rows 101 18 18.46 0.0005 costs 0 (Real.sqrt ((101:ℝ)-2)) := by
  have hp := initial_rows h 79 (by decide)
  rw [show edge 0 = 0 by simp [edge,ChartMiddle.edge],
    show edge (79+1) = Real.sqrt ((101:ℝ)-2) by norm_num [edge,ChartMiddle.edge]] at hp
  exact hp

theorem checked_of_inputs (h : Chain 101 (panel 365 74 (43/250) ChartHighAnchor.starts))
    (moments : Inputs) : ChartPartition.Checked 101 18 18.4 :=
  ChartHighFrame101.checked ChartHighQuotient.First.psi 74 (ChartHighAnchor.ofChain h)
    (ChartHighQuotient.First.quotients74 _ rfl) (rows moments)

end ChartHighRows
end SphericalCovering
