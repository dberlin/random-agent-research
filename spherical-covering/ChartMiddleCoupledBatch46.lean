module

public import ChartMiddleCoupledBatch

@[expose] public section
namespace SphericalCovering.ChartMiddle.Coupled.Pilot
open ChartGaussian.Moments
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

/-- The three affine pieces lie below the damped root. After the left
piece the cost falls rapidly enough to absorb the growing graph weights. -/
def row (j : ℕ) : Row :=
  let y := ymax j
  let z := max (81/100) (max (y-9/10) ((11*y+9)/20))
  ⟨z, (33/25)/z+(3/50)*y/z^2⟩

private theorem checkedRows : (List.range 180).all (fun j => (row j).check j) = true := by
  decide +kernel

/-- The same law and tangent cover both closed quarter endpoints and
all 180 angular cells, conditional only on the separate concentration box
when this statement is used to certify an actual radius. -/
theorem rows (j : ℕ) (hj : j < 180) : CoversRow j :=
  Row.covers (List.all_eq_true.mp checkedRows j (List.mem_range.mpr hj)) hj
    (Fin.castLEEmb (by decide))

end SphericalCovering.ChartMiddle.Coupled.Pilot
