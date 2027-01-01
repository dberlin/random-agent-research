module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_640 : Lower (block 3 640) (-722108) (-722108) := by
  unfold Lower
  decide +kernel

theorem prefix_3_648 : Lower (block 3 648) (-769254) (-769254) := by
  unfold Lower
  decide +kernel

theorem prefix_3_656 : Lower (block 3 656) (-816439) (-816439) := by
  unfold Lower
  decide +kernel

theorem prefix_3_664 : Lower (block 3 664) (-863691) (-863691) := by
  unfold Lower
  decide +kernel

theorem prefix_3_672 : Lower (block 3 672) (-911009) (-911009) := by
  unfold Lower
  decide +kernel

theorem prefix_3_680 : Lower (block 3 680) (-958368) (-958368) := by
  unfold Lower
  decide +kernel

theorem prefix_3_688 : Lower (block 3 688) (-1005812) (-1005812) := by
  unfold Lower
  decide +kernel

theorem prefix_3_696 : Lower (block 3 696) (-1053315) (-1053315) := by
  unfold Lower
  decide +kernel

theorem prefix_4_640 : Lower (block 4 640) (-1491362) (-1491362) := by
  exact merge prefix_3_640 prefix_3_648 rfl

theorem prefix_4_656 : Lower (block 4 656) (-1680130) (-1680130) := by
  exact merge prefix_3_656 prefix_3_664 rfl

theorem prefix_4_672 : Lower (block 4 672) (-1869377) (-1869377) := by
  exact merge prefix_3_672 prefix_3_680 rfl

theorem prefix_4_688 : Lower (block 4 688) (-2059127) (-2059127) := by
  exact merge prefix_3_688 prefix_3_696 rfl

theorem prefix_5_640 : Lower (block 5 640) (-3171492) (-3171492) := by
  exact merge prefix_4_640 prefix_4_656 rfl

theorem prefix_5_672 : Lower (block 5 672) (-3928504) (-3928504) := by
  exact merge prefix_4_672 prefix_4_688 rfl

theorem prefix_6_640 : Lower (block 6 640) (-7099996) (-7099996) := by
  exact merge prefix_5_640 prefix_5_672 rfl

end PachSelection.Orthant.Disphenoid.Band
