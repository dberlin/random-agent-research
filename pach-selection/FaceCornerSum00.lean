module

public import FaceCornerFirst

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_16 : Lower (block 3 16) 3097075 390141 := by
  unfold Lower
  decide +kernel

theorem prefix_3_24 : Lower (block 3 24) 3042268 383275 := by
  unfold Lower
  decide +kernel

theorem prefix_3_32 : Lower (block 3 32) 2987715 376441 := by
  unfold Lower
  decide +kernel

theorem prefix_3_40 : Lower (block 3 40) 2933442 369642 := by
  unfold Lower
  decide +kernel

theorem prefix_3_48 : Lower (block 3 48) 2879428 362877 := by
  unfold Lower
  decide +kernel

theorem prefix_3_56 : Lower (block 3 56) 2825671 356145 := by
  unfold Lower
  decide +kernel

theorem prefix_4_16 : Lower (block 4 16) 6139343 390141 := by
  exact merge prefix_3_16 prefix_3_24 rfl

theorem prefix_4_32 : Lower (block 4 32) 5921157 376441 := by
  exact merge prefix_3_32 prefix_3_40 rfl

theorem prefix_4_48 : Lower (block 4 48) 5705099 362877 := by
  exact merge prefix_3_48 prefix_3_56 rfl

theorem prefix_5_0 : Lower (block 5 0) 12499079 403984 := by
  exact merge prefix_4_0 prefix_4_16 rfl

theorem prefix_5_32 : Lower (block 5 32) 11626256 376441 := by
  exact merge prefix_4_32 prefix_4_48 rfl

theorem prefix_6_0 : Lower (block 6 0) 24125335 403984 := by
  exact merge prefix_5_0 prefix_5_32 rfl

end PachSelection.Orthant.Disphenoid.Band
