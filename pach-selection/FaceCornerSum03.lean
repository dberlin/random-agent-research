module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_192 : Lower (block 3 192) 1945621 245944 := by
  unfold Lower
  decide +kernel

theorem prefix_3_200 : Lower (block 3 200) 1895562 239682 := by
  unfold Lower
  decide +kernel

theorem prefix_3_208 : Lower (block 3 208) 1845669 233434 := by
  unfold Lower
  decide +kernel

theorem prefix_3_216 : Lower (block 3 216) 1795933 227208 := by
  unfold Lower
  decide +kernel

theorem prefix_3_224 : Lower (block 3 224) 1746346 221001 := by
  unfold Lower
  decide +kernel

theorem prefix_3_232 : Lower (block 3 232) 1696903 214813 := by
  unfold Lower
  decide +kernel

theorem prefix_3_240 : Lower (block 3 240) 1647603 208644 := by
  unfold Lower
  decide +kernel

theorem prefix_3_248 : Lower (block 3 248) 1598454 202494 := by
  unfold Lower
  decide +kernel

theorem prefix_4_192 : Lower (block 4 192) 3841183 245944 := by
  exact merge prefix_3_192 prefix_3_200 rfl

theorem prefix_4_208 : Lower (block 4 208) 3641602 233434 := by
  exact merge prefix_3_208 prefix_3_216 rfl

theorem prefix_4_224 : Lower (block 4 224) 3443249 221001 := by
  exact merge prefix_3_224 prefix_3_232 rfl

theorem prefix_4_240 : Lower (block 4 240) 3246057 208644 := by
  exact merge prefix_3_240 prefix_3_248 rfl

theorem prefix_5_192 : Lower (block 5 192) 7482785 245944 := by
  exact merge prefix_4_192 prefix_4_208 rfl

theorem prefix_5_224 : Lower (block 5 224) 6689306 221001 := by
  exact merge prefix_4_224 prefix_4_240 rfl

theorem prefix_6_192 : Lower (block 6 192) 14172091 245944 := by
  exact merge prefix_5_192 prefix_5_224 rfl

end PachSelection.Orthant.Disphenoid.Band
