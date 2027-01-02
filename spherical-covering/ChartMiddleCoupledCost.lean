module

public import ChartMiddleCoupledBudget
public import ChartMiddleCoupledPilot
public import ChartMiddleRegularPilot

@[expose] public section
namespace SphericalCovering.ChartMiddle.Coupled.Pilot
open ChartGaussian.Moments
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000

/-- Coordinates of the five *contracted* upper bounds in the triangular
`Cost.t3` basis, not enclosures of individual raw moments. -/
def prices : Cost.Pattern → Cost.Box
  | [3,3] => ⟨24921/1000000,24921/1000000⟩
  | [3,2,1] => ⟨5185/1000000,5185/1000000⟩
  | [3,1,1,1] => ⟨2493/1000000,2493/1000000⟩
  | [2,2,2] => ⟨1255/1000000,1255/1000000⟩
  | [2,2,1,1] => ⟨280/1000000,280/1000000⟩
  | _ => ⟨0,0⟩

def price : Cost.Data := { Regular.Pilot90.row with
  e := ⟨2084/100000,2084/100000⟩, ell := ⟨4799/10000,4799/10000⟩, cubic := prices }

theorem better : Compute.better proposal price = true := by decide +kernel
theorem pass : Cost.valid 46 9 180 90 N46K9.hats price = true := by decide +kernel

/-- All tangential moments and the comparison for the entire second
quarter of the ninth band, derived from the single chart at panel 22. -/
theorem band {u : ℝ} (hu : u ∈ slab 46 9 1) (w : Fin 4 ↪ Fin 46) :
    let b := ((proposal.law.signed 5).choice 5 w (parameter u)).band
      9 180 90 price.δ price.R N46K9.hats
    b.Scalar ∧ Certified (fun F => RegularChecks F b.input u) := by
  have hp : valid 46 (ChartMiddle.top 46 9) N46K9.hats = true := by
    rw [show ChartMiddle.top 46 9 = N46K9.top by norm_num [ChartMiddle.top,over,N46K9.top]]
    exact N46K9.checked
  have hz := (chart hu).1
  refine ⟨⟨?_,?_,?_,?_,le_rfl,rfl,interpolates (by decide) _ rfl rfl,support,
    fun _ hj => valid_sound hp hj,
    (Compute.dominates better).comparison hz pass (by decide) (by decide) w⟩,regular hu 5 w price.δ⟩
  all_goals norm_num [Choice.band,Choice.input,price,Regular.Pilot90.row,ChartMiddle.top,over]

end SphericalCovering.ChartMiddle.Coupled.Pilot
