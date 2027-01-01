module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_960 : Lower (block 3 960) (-2685737) (-2685737) := by
  unfold Lower
  decide +kernel

theorem prefix_3_968 : Lower (block 3 968) (-2737957) (-2737957) := by
  unfold Lower
  decide +kernel

theorem prefix_3_976 : Lower (block 3 976) (-2790385) (-2790385) := by
  unfold Lower
  decide +kernel

theorem prefix_3_984 : Lower (block 3 984) (-2843036) (-2843036) := by
  unfold Lower
  decide +kernel

theorem prefix_3_992 : Lower (block 3 992) (-2895908) (-2895908) := by
  unfold Lower
  decide +kernel

theorem prefix_3_1000 : Lower (block 3 1000) (-2949008) (-2949008) := by
  unfold Lower
  decide +kernel

theorem prefix_3_1008 : Lower (block 3 1008) (-3002325) (-3002325) := by
  unfold Lower
  decide +kernel

theorem prefix_3_1016 : Lower (block 3 1016) (-3055880) (-3055880) := by
  unfold Lower
  decide +kernel

theorem prefix_4_960 : Lower (block 4 960) (-5423694) (-5423694) := by
  exact merge prefix_3_960 prefix_3_968 rfl

theorem prefix_4_976 : Lower (block 4 976) (-5633421) (-5633421) := by
  exact merge prefix_3_976 prefix_3_984 rfl

theorem prefix_4_992 : Lower (block 4 992) (-5844916) (-5844916) := by
  exact merge prefix_3_992 prefix_3_1000 rfl

theorem prefix_4_1008 : Lower (block 4 1008) (-6058205) (-6058205) := by
  exact merge prefix_3_1008 prefix_3_1016 rfl

theorem prefix_5_960 : Lower (block 5 960) (-11057115) (-11057115) := by
  exact merge prefix_4_960 prefix_4_976 rfl

theorem prefix_5_992 : Lower (block 5 992) (-11903121) (-11903121) := by
  exact merge prefix_4_992 prefix_4_1008 rfl

theorem prefix_6_960 : Lower (block 6 960) (-22960236) (-22960236) := by
  exact merge prefix_5_960 prefix_5_992 rfl

end PachSelection.Orthant.Disphenoid.Band
