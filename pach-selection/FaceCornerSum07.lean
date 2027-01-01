module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_448 : Lower (block 3 448) 402789 52918 := by
  unfold Lower
  decide +kernel

theorem prefix_3_456 : Lower (block 3 456) 355842 47045 := by
  unfold Lower
  decide +kernel

theorem prefix_3_464 : Lower (block 3 464) 308914 41180 := by
  unfold Lower
  decide +kernel

theorem prefix_3_472 : Lower (block 3 472) 262030 35318 := by
  unfold Lower
  decide +kernel

theorem prefix_3_480 : Lower (block 3 480) 215175 29457 := by
  unfold Lower
  decide +kernel

theorem prefix_3_488 : Lower (block 3 488) 168327 23603 := by
  unfold Lower
  decide +kernel

theorem prefix_3_496 : Lower (block 3 496) 121502 17747 := by
  unfold Lower
  decide +kernel

theorem prefix_3_504 : Lower (block 3 504) 74701 11897 := by
  unfold Lower
  decide +kernel

theorem prefix_4_448 : Lower (block 4 448) 758631 52918 := by
  exact merge prefix_3_448 prefix_3_456 rfl

theorem prefix_4_464 : Lower (block 4 464) 570944 41180 := by
  exact merge prefix_3_464 prefix_3_472 rfl

theorem prefix_4_480 : Lower (block 4 480) 383502 29457 := by
  exact merge prefix_3_480 prefix_3_488 rfl

theorem prefix_4_496 : Lower (block 4 496) 196203 17747 := by
  exact merge prefix_3_496 prefix_3_504 rfl

theorem prefix_5_448 : Lower (block 5 448) 1329575 52918 := by
  exact merge prefix_4_448 prefix_4_464 rfl

theorem prefix_5_480 : Lower (block 5 480) 579705 29457 := by
  exact merge prefix_4_480 prefix_4_496 rfl

theorem prefix_6_448 : Lower (block 6 448) 1909280 52918 := by
  exact merge prefix_5_448 prefix_5_480 rfl

end PachSelection.Orthant.Disphenoid.Band
