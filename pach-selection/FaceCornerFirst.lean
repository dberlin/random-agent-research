module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_0_0 : decade 0 0 = true := by decide +kernel

theorem prefix_3_0 : Lower (block 3 0) 3207559 403984 := by
  unfold Lower
  decide +kernel

theorem prefix_3_8 : Lower (block 3 8) 3152177 397045 := by
  unfold Lower
  decide +kernel

theorem prefix_4_0 : Lower (block 4 0) 6359736 403984 := by
  exact merge prefix_3_0 prefix_3_8 rfl

end PachSelection.Orthant.Disphenoid.Band
