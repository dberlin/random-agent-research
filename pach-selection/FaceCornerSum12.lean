module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_768 : Lower (block 3 768) (-1484707) (-1484707) := by
  unfold Lower
  decide +kernel

theorem prefix_3_776 : Lower (block 3 776) (-1533132) (-1533132) := by
  unfold Lower
  decide +kernel

theorem prefix_3_784 : Lower (block 3 784) (-1581661) (-1581661) := by
  unfold Lower
  decide +kernel

theorem prefix_3_792 : Lower (block 3 792) (-1630309) (-1630309) := by
  unfold Lower
  decide +kernel

theorem prefix_3_800 : Lower (block 3 800) (-1679079) (-1679079) := by
  unfold Lower
  decide +kernel

theorem prefix_3_808 : Lower (block 3 808) (-1727978) (-1727978) := by
  unfold Lower
  decide +kernel

theorem prefix_3_816 : Lower (block 3 816) (-1776996) (-1776996) := by
  unfold Lower
  decide +kernel

theorem prefix_3_824 : Lower (block 3 824) (-1826148) (-1826148) := by
  unfold Lower
  decide +kernel

theorem prefix_4_768 : Lower (block 4 768) (-3017839) (-3017839) := by
  exact merge prefix_3_768 prefix_3_776 rfl

theorem prefix_4_784 : Lower (block 4 784) (-3211970) (-3211970) := by
  exact merge prefix_3_784 prefix_3_792 rfl

theorem prefix_4_800 : Lower (block 4 800) (-3407057) (-3407057) := by
  exact merge prefix_3_800 prefix_3_808 rfl

theorem prefix_4_816 : Lower (block 4 816) (-3603144) (-3603144) := by
  exact merge prefix_3_816 prefix_3_824 rfl

theorem prefix_5_768 : Lower (block 5 768) (-6229809) (-6229809) := by
  exact merge prefix_4_768 prefix_4_784 rfl

theorem prefix_5_800 : Lower (block 5 800) (-7010201) (-7010201) := by
  exact merge prefix_4_800 prefix_4_816 rfl

theorem prefix_6_768 : Lower (block 6 768) (-13240010) (-13240010) := by
  exact merge prefix_5_768 prefix_5_800 rfl

end PachSelection.Orthant.Disphenoid.Band
