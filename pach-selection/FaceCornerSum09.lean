module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_576 : Lower (block 3 576) (-346453) (-346453) := by
  unfold Lower
  decide +kernel

theorem prefix_3_584 : Lower (block 3 584) (-393294) (-393294) := by
  unfold Lower
  decide +kernel

theorem prefix_3_592 : Lower (block 3 592) (-440173) (-440173) := by
  unfold Lower
  decide +kernel

theorem prefix_3_600 : Lower (block 3 600) (-487066) (-487066) := by
  unfold Lower
  decide +kernel

theorem prefix_3_608 : Lower (block 3 608) (-534003) (-534003) := by
  unfold Lower
  decide +kernel

theorem prefix_3_616 : Lower (block 3 616) (-580968) (-580968) := by
  unfold Lower
  decide +kernel

theorem prefix_3_624 : Lower (block 3 624) (-627967) (-627967) := by
  unfold Lower
  decide +kernel

theorem prefix_3_632 : Lower (block 3 632) (-675017) (-675017) := by
  unfold Lower
  decide +kernel

theorem prefix_4_576 : Lower (block 4 576) (-739747) (-739747) := by
  exact merge prefix_3_576 prefix_3_584 rfl

theorem prefix_4_592 : Lower (block 4 592) (-927239) (-927239) := by
  exact merge prefix_3_592 prefix_3_600 rfl

theorem prefix_4_608 : Lower (block 4 608) (-1114971) (-1114971) := by
  exact merge prefix_3_608 prefix_3_616 rfl

theorem prefix_4_624 : Lower (block 4 624) (-1302984) (-1302984) := by
  exact merge prefix_3_624 prefix_3_632 rfl

theorem prefix_5_576 : Lower (block 5 576) (-1666986) (-1666986) := by
  exact merge prefix_4_576 prefix_4_592 rfl

theorem prefix_5_608 : Lower (block 5 608) (-2417955) (-2417955) := by
  exact merge prefix_4_608 prefix_4_624 rfl

theorem prefix_6_576 : Lower (block 6 576) (-4084941) (-4084941) := by
  exact merge prefix_5_576 prefix_5_608 rfl

end PachSelection.Orthant.Disphenoid.Band
