module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_896 : Lower (block 3 896) (-2275072) (-2275072) := by
  unfold Lower
  decide +kernel

theorem prefix_3_904 : Lower (block 3 904) (-2325760) (-2325760) := by
  unfold Lower
  decide +kernel

theorem prefix_3_912 : Lower (block 3 912) (-2376619) (-2376619) := by
  unfold Lower
  decide +kernel

theorem prefix_3_920 : Lower (block 3 920) (-2427662) (-2427662) := by
  unfold Lower
  decide +kernel

theorem prefix_3_928 : Lower (block 3 928) (-2478896) (-2478896) := by
  unfold Lower
  decide +kernel

theorem prefix_3_936 : Lower (block 3 936) (-2530303) (-2530303) := by
  unfold Lower
  decide +kernel

theorem prefix_3_944 : Lower (block 3 944) (-2581916) (-2581916) := by
  unfold Lower
  decide +kernel

theorem prefix_3_952 : Lower (block 3 952) (-2633727) (-2633727) := by
  unfold Lower
  decide +kernel

theorem prefix_4_896 : Lower (block 4 896) (-4600832) (-4600832) := by
  exact merge prefix_3_896 prefix_3_904 rfl

theorem prefix_4_912 : Lower (block 4 912) (-4804281) (-4804281) := by
  exact merge prefix_3_912 prefix_3_920 rfl

theorem prefix_4_928 : Lower (block 4 928) (-5009199) (-5009199) := by
  exact merge prefix_3_928 prefix_3_936 rfl

theorem prefix_4_944 : Lower (block 4 944) (-5215643) (-5215643) := by
  exact merge prefix_3_944 prefix_3_952 rfl

theorem prefix_5_896 : Lower (block 5 896) (-9405113) (-9405113) := by
  exact merge prefix_4_896 prefix_4_912 rfl

theorem prefix_5_928 : Lower (block 5 928) (-10224842) (-10224842) := by
  exact merge prefix_4_928 prefix_4_944 rfl

theorem prefix_6_896 : Lower (block 6 896) (-19629955) (-19629955) := by
  exact merge prefix_5_896 prefix_5_928 rfl

end PachSelection.Orthant.Disphenoid.Band
