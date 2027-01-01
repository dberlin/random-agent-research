module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_320 : Lower (block 3 320) 1161603 147831 := by
  unfold Lower
  decide +kernel

theorem prefix_3_328 : Lower (block 3 328) 1113609 141823 := by
  unfold Lower
  decide +kernel

theorem prefix_3_336 : Lower (block 3 336) 1065705 135831 := by
  unfold Lower
  decide +kernel

theorem prefix_3_344 : Lower (block 3 344) 1017899 129850 := by
  unfold Lower
  decide +kernel

theorem prefix_3_352 : Lower (block 3 352) 970177 123882 := by
  unfold Lower
  decide +kernel

theorem prefix_3_360 : Lower (block 3 360) 922534 117919 := by
  unfold Lower
  decide +kernel

theorem prefix_3_368 : Lower (block 3 368) 874958 111970 := by
  unfold Lower
  decide +kernel

theorem prefix_3_376 : Lower (block 3 376) 827464 106028 := by
  unfold Lower
  decide +kernel

theorem prefix_4_320 : Lower (block 4 320) 2275212 147831 := by
  exact merge prefix_3_320 prefix_3_328 rfl

theorem prefix_4_336 : Lower (block 4 336) 2083604 135831 := by
  exact merge prefix_3_336 prefix_3_344 rfl

theorem prefix_4_352 : Lower (block 4 352) 1892711 123882 := by
  exact merge prefix_3_352 prefix_3_360 rfl

theorem prefix_4_368 : Lower (block 4 368) 1702422 111970 := by
  exact merge prefix_3_368 prefix_3_376 rfl

theorem prefix_5_320 : Lower (block 5 320) 4358816 147831 := by
  exact merge prefix_4_320 prefix_4_336 rfl

theorem prefix_5_352 : Lower (block 5 352) 3595133 123882 := by
  exact merge prefix_4_352 prefix_4_368 rfl

theorem prefix_6_320 : Lower (block 6 320) 7953949 147831 := by
  exact merge prefix_5_320 prefix_5_352 rfl

end PachSelection.Orthant.Disphenoid.Band
