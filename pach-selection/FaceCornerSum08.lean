module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_512 : Lower (block 3 512) 27905 6047 := by
  unfold Lower
  decide +kernel

theorem prefix_3_520 : Lower (block 3 520) (-18877) (-18877) := by
  unfold Lower
  decide +kernel

theorem prefix_3_528 : Lower (block 3 528) (-65660) (-65660) := by
  unfold Lower
  decide +kernel

theorem prefix_3_536 : Lower (block 3 536) (-112434) (-112434) := by
  unfold Lower
  decide +kernel

theorem prefix_3_544 : Lower (block 3 544) (-159226) (-159226) := by
  unfold Lower
  decide +kernel

theorem prefix_3_552 : Lower (block 3 552) (-206007) (-206007) := by
  unfold Lower
  decide +kernel

theorem prefix_3_560 : Lower (block 3 560) (-252808) (-252808) := by
  unfold Lower
  decide +kernel

theorem prefix_3_568 : Lower (block 3 568) (-299624) (-299624) := by
  unfold Lower
  decide +kernel

theorem prefix_4_512 : Lower (block 4 512) 9028 6047 := by
  exact merge prefix_3_512 prefix_3_520 rfl

theorem prefix_4_528 : Lower (block 4 528) (-178094) (-178094) := by
  exact merge prefix_3_528 prefix_3_536 rfl

theorem prefix_4_544 : Lower (block 4 544) (-365233) (-365233) := by
  exact merge prefix_3_544 prefix_3_552 rfl

theorem prefix_4_560 : Lower (block 4 560) (-552432) (-552432) := by
  exact merge prefix_3_560 prefix_3_568 rfl

theorem prefix_5_512 : Lower (block 5 512) (-169066) (-169066) := by
  exact merge prefix_4_512 prefix_4_528 rfl

theorem prefix_5_544 : Lower (block 5 544) (-917665) (-917665) := by
  exact merge prefix_4_544 prefix_4_560 rfl

theorem prefix_6_512 : Lower (block 6 512) (-1086731) (-1086731) := by
  exact merge prefix_5_512 prefix_5_544 rfl

end PachSelection.Orthant.Disphenoid.Band
