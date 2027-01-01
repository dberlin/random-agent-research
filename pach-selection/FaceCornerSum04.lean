module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_256 : Lower (block 3 256) 1549429 196358 := by
  unfold Lower
  decide +kernel

theorem prefix_3_264 : Lower (block 3 264) 1500532 190237 := by
  unfold Lower
  decide +kernel

theorem prefix_3_272 : Lower (block 3 272) 1451773 184138 := by
  unfold Lower
  decide +kernel

theorem prefix_3_280 : Lower (block 3 280) 1403130 178046 := by
  unfold Lower
  decide +kernel

theorem prefix_3_288 : Lower (block 3 288) 1354607 171976 := by
  unfold Lower
  decide +kernel

theorem prefix_3_296 : Lower (block 3 296) 1306194 165918 := by
  unfold Lower
  decide +kernel

theorem prefix_3_304 : Lower (block 3 304) 1257895 159875 := by
  unfold Lower
  decide +kernel

theorem prefix_3_312 : Lower (block 3 312) 1209692 153846 := by
  unfold Lower
  decide +kernel

theorem prefix_4_256 : Lower (block 4 256) 3049961 196358 := by
  exact merge prefix_3_256 prefix_3_264 rfl

theorem prefix_4_272 : Lower (block 4 272) 2854903 184138 := by
  exact merge prefix_3_272 prefix_3_280 rfl

theorem prefix_4_288 : Lower (block 4 288) 2660801 171976 := by
  exact merge prefix_3_288 prefix_3_296 rfl

theorem prefix_4_304 : Lower (block 4 304) 2467587 159875 := by
  exact merge prefix_3_304 prefix_3_312 rfl

theorem prefix_5_256 : Lower (block 5 256) 5904864 196358 := by
  exact merge prefix_4_256 prefix_4_272 rfl

theorem prefix_5_288 : Lower (block 5 288) 5128388 171976 := by
  exact merge prefix_4_288 prefix_4_304 rfl

theorem prefix_6_256 : Lower (block 6 256) 11033252 196358 := by
  exact merge prefix_5_256 prefix_5_288 rfl

end PachSelection.Orthant.Disphenoid.Band
