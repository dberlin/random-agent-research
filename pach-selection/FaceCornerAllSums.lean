module

public import FaceCornerSum00
public import FaceCornerSum01
public import FaceCornerSum02
public import FaceCornerSum03
public import FaceCornerSum04
public import FaceCornerSum05
public import FaceCornerSum06
public import FaceCornerSum07
public import FaceCornerSum08
public import FaceCornerSum09
public import FaceCornerSum10
public import FaceCornerSum11
public import FaceCornerSum12
public import FaceCornerSum13
public import FaceCornerSum14
public import FaceCornerSum15

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_7_0 : Lower (block 7 0) 44824306 403984 := by
  exact merge prefix_6_0 prefix_6_64 rfl

theorem prefix_7_128 : Lower (block 7 128) 31559978 296878 := by
  exact merge prefix_6_128 prefix_6_192 rfl

theorem prefix_7_256 : Lower (block 7 256) 18987201 196358 := by
  exact merge prefix_6_256 prefix_6_320 rfl

theorem prefix_7_384 : Lower (block 7 384) 6827082 100098 := by
  exact merge prefix_6_384 prefix_6_448 rfl

theorem prefix_7_512 : Lower (block 7 512) (-5171672) (-5171672) := by
  exact merge prefix_6_512 prefix_6_576 rfl

theorem prefix_7_640 : Lower (block 7 640) (-17246664) (-17246664) := by
  exact merge prefix_6_640 prefix_6_704 rfl

theorem prefix_7_768 : Lower (block 7 768) (-29635685) (-29635685) := by
  exact merge prefix_6_768 prefix_6_832 rfl

theorem prefix_7_896 : Lower (block 7 896) (-42590191) (-42590191) := by
  exact merge prefix_6_896 prefix_6_960 rfl

theorem prefix_8_0 : Lower (block 8 0) 76384284 403984 := by
  exact merge prefix_7_0 prefix_7_128 rfl

theorem prefix_8_256 : Lower (block 8 256) 25814283 196358 := by
  exact merge prefix_7_256 prefix_7_384 rfl

theorem prefix_8_512 : Lower (block 8 512) (-22418336) (-22418336) := by
  exact merge prefix_7_512 prefix_7_640 rfl

theorem prefix_8_768 : Lower (block 8 768) (-72225876) (-72225876) := by
  exact merge prefix_7_768 prefix_7_896 rfl

theorem prefix_9_0 : Lower (block 9 0) 102198567 403984 := by
  exact merge prefix_8_0 prefix_8_256 rfl

theorem prefix_9_512 : Lower (block 9 512) (-94644212) (-94644212) := by
  exact merge prefix_8_512 prefix_8_768 rfl

theorem prefix_10_0 : Lower (block 10 0) 7554355 403984 := by
  exact merge prefix_9_0 prefix_9_512 rfl

end PachSelection.Orthant.Disphenoid.Band
