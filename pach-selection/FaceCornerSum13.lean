module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_832 : Lower (block 3 832) (-1875438) (-1875438) := by
  unfold Lower
  decide +kernel

theorem prefix_3_840 : Lower (block 3 840) (-1924852) (-1924852) := by
  unfold Lower
  decide +kernel

theorem prefix_3_848 : Lower (block 3 848) (-1974427) (-1974427) := by
  unfold Lower
  decide +kernel

theorem prefix_3_856 : Lower (block 3 856) (-2024145) (-2024145) := by
  unfold Lower
  decide +kernel

theorem prefix_3_864 : Lower (block 3 864) (-2074009) (-2074009) := by
  unfold Lower
  decide +kernel

theorem prefix_3_872 : Lower (block 3 872) (-2124033) (-2124033) := by
  unfold Lower
  decide +kernel

theorem prefix_3_880 : Lower (block 3 880) (-2174215) (-2174215) := by
  unfold Lower
  decide +kernel

theorem prefix_3_888 : Lower (block 3 888) (-2224556) (-2224556) := by
  unfold Lower
  decide +kernel

theorem prefix_4_832 : Lower (block 4 832) (-3800290) (-3800290) := by
  exact merge prefix_3_832 prefix_3_840 rfl

theorem prefix_4_848 : Lower (block 4 848) (-3998572) (-3998572) := by
  exact merge prefix_3_848 prefix_3_856 rfl

theorem prefix_4_864 : Lower (block 4 864) (-4198042) (-4198042) := by
  exact merge prefix_3_864 prefix_3_872 rfl

theorem prefix_4_880 : Lower (block 4 880) (-4398771) (-4398771) := by
  exact merge prefix_3_880 prefix_3_888 rfl

theorem prefix_5_832 : Lower (block 5 832) (-7798862) (-7798862) := by
  exact merge prefix_4_832 prefix_4_848 rfl

theorem prefix_5_864 : Lower (block 5 864) (-8596813) (-8596813) := by
  exact merge prefix_4_864 prefix_4_880 rfl

theorem prefix_6_832 : Lower (block 6 832) (-16395675) (-16395675) := by
  exact merge prefix_5_832 prefix_5_864 rfl

end PachSelection.Orthant.Disphenoid.Band
