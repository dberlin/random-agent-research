module

public import FaceCornerAllRows
public import FaceCornerAllSums

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem verified_grid : Grid 1024 (fun i => (coefficient i:ℝ)/1000000) :=
  endpoint_grid all_rows prefix_10_0 (by norm_num)

end PachSelection.Orthant.Disphenoid.Band
