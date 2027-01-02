module

public import ChartParityRows
public import ChartParityMeshDelta
public import ChartParityProof.M105I45

@[expose] public section
namespace SphericalCovering.ChartParity105I45
open ChartPartition

/-- Both dimensions use the same shift chain and the same signed mesh.
The physical edges, pivot weights and final inequalities use n itself. -/
theorem paired {n : ℕ} (hn : n = 103 ∨ n = 105) :
    Checked n (edge n 45) (edge n 46) :=
  ChartParityMesh.checked_of_models hn (path n hn) (price_fits n hn true) (price_fits n hn false)
    (ChartParityRows.rows hn (inputs n hn))

end SphericalCovering.ChartParity105I45
