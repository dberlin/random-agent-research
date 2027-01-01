module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_704 : Lower (block 3 704) (-1100913) (-1100913) := by
  unfold Lower
  decide +kernel

theorem prefix_3_712 : Lower (block 3 712) (-1148566) (-1148566) := by
  unfold Lower
  decide +kernel

theorem prefix_3_720 : Lower (block 3 720) (-1196314) (-1196314) := by
  unfold Lower
  decide +kernel

theorem prefix_3_728 : Lower (block 3 728) (-1244149) (-1244149) := by
  unfold Lower
  decide +kernel

theorem prefix_3_736 : Lower (block 3 736) (-1292065) (-1292065) := by
  unfold Lower
  decide +kernel

theorem prefix_3_744 : Lower (block 3 744) (-1340080) (-1340080) := by
  unfold Lower
  decide +kernel

theorem prefix_3_752 : Lower (block 3 752) (-1388185) (-1388185) := by
  unfold Lower
  decide +kernel

theorem prefix_3_760 : Lower (block 3 760) (-1436396) (-1436396) := by
  unfold Lower
  decide +kernel

theorem prefix_4_704 : Lower (block 4 704) (-2249479) (-2249479) := by
  exact merge prefix_3_704 prefix_3_712 rfl

theorem prefix_4_720 : Lower (block 4 720) (-2440463) (-2440463) := by
  exact merge prefix_3_720 prefix_3_728 rfl

theorem prefix_4_736 : Lower (block 4 736) (-2632145) (-2632145) := by
  exact merge prefix_3_736 prefix_3_744 rfl

theorem prefix_4_752 : Lower (block 4 752) (-2824581) (-2824581) := by
  exact merge prefix_3_752 prefix_3_760 rfl

theorem prefix_5_704 : Lower (block 5 704) (-4689942) (-4689942) := by
  exact merge prefix_4_704 prefix_4_720 rfl

theorem prefix_5_736 : Lower (block 5 736) (-5456726) (-5456726) := by
  exact merge prefix_4_736 prefix_4_752 rfl

theorem prefix_6_704 : Lower (block 6 704) (-10146668) (-10146668) := by
  exact merge prefix_5_704 prefix_5_736 rfl

end PachSelection.Orthant.Disphenoid.Band
