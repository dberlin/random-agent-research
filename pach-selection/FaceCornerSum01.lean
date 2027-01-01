module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_64 : Lower (block 3 64) 2772159 349442 := by
  unfold Lower
  decide +kernel

theorem prefix_3_72 : Lower (block 3 72) 2718903 342770 := by
  unfold Lower
  decide +kernel

theorem prefix_3_80 : Lower (block 3 80) 2665871 336130 := by
  unfold Lower
  decide +kernel

theorem prefix_3_88 : Lower (block 3 88) 2613087 329519 := by
  unfold Lower
  decide +kernel

theorem prefix_3_96 : Lower (block 3 96) 2560531 322936 := by
  unfold Lower
  decide +kernel

theorem prefix_3_104 : Lower (block 3 104) 2508196 316381 := by
  unfold Lower
  decide +kernel

theorem prefix_3_112 : Lower (block 3 112) 2456071 309854 := by
  unfold Lower
  decide +kernel

theorem prefix_3_120 : Lower (block 3 120) 2404153 303355 := by
  unfold Lower
  decide +kernel

theorem prefix_4_64 : Lower (block 4 64) 5491062 349442 := by
  exact merge prefix_3_64 prefix_3_72 rfl

theorem prefix_4_80 : Lower (block 4 80) 5278958 336130 := by
  exact merge prefix_3_80 prefix_3_88 rfl

theorem prefix_4_96 : Lower (block 4 96) 5068727 322936 := by
  exact merge prefix_3_96 prefix_3_104 rfl

theorem prefix_4_112 : Lower (block 4 112) 4860224 309854 := by
  exact merge prefix_3_112 prefix_3_120 rfl

theorem prefix_5_64 : Lower (block 5 64) 10770020 349442 := by
  exact merge prefix_4_64 prefix_4_80 rfl

theorem prefix_5_96 : Lower (block 5 96) 9928951 322936 := by
  exact merge prefix_4_96 prefix_4_112 rfl

theorem prefix_6_64 : Lower (block 6 64) 20698971 349442 := by
  exact merge prefix_5_64 prefix_5_96 rfl

end PachSelection.Orthant.Disphenoid.Band
