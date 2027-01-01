module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_128 : Lower (block 3 128) 2352437 296878 := by
  unfold Lower
  decide +kernel

theorem prefix_3_136 : Lower (block 3 136) 2300916 290426 := by
  unfold Lower
  decide +kernel

theorem prefix_3_144 : Lower (block 3 144) 2249608 284004 := by
  unfold Lower
  decide +kernel

theorem prefix_3_152 : Lower (block 3 152) 2198483 277600 := by
  unfold Lower
  decide +kernel

theorem prefix_3_160 : Lower (block 3 160) 2147558 271227 := by
  unfold Lower
  decide +kernel

theorem prefix_3_168 : Lower (block 3 168) 2096800 264872 := by
  unfold Lower
  decide +kernel

theorem prefix_3_176 : Lower (block 3 176) 2046242 258543 := by
  unfold Lower
  decide +kernel

theorem prefix_3_184 : Lower (block 3 184) 1995843 252231 := by
  unfold Lower
  decide +kernel

theorem prefix_4_128 : Lower (block 4 128) 4653353 296878 := by
  exact merge prefix_3_128 prefix_3_136 rfl

theorem prefix_4_144 : Lower (block 4 144) 4448091 284004 := by
  exact merge prefix_3_144 prefix_3_152 rfl

theorem prefix_4_160 : Lower (block 4 160) 4244358 271227 := by
  exact merge prefix_3_160 prefix_3_168 rfl

theorem prefix_4_176 : Lower (block 4 176) 4042085 258543 := by
  exact merge prefix_3_176 prefix_3_184 rfl

theorem prefix_5_128 : Lower (block 5 128) 9101444 296878 := by
  exact merge prefix_4_128 prefix_4_144 rfl

theorem prefix_5_160 : Lower (block 5 160) 8286443 271227 := by
  exact merge prefix_4_160 prefix_4_176 rfl

theorem prefix_6_128 : Lower (block 6 128) 17387887 296878 := by
  exact merge prefix_5_128 prefix_5_160 rfl

end PachSelection.Orthant.Disphenoid.Band
