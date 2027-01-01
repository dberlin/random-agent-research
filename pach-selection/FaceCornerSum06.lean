module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem prefix_3_384 : Lower (block 3 384) 780047 100098 := by
  unfold Lower
  decide +kernel

theorem prefix_3_392 : Lower (block 3 392) 732702 94176 := by
  unfold Lower
  decide +kernel

theorem prefix_3_400 : Lower (block 3 400) 685407 88259 := by
  unfold Lower
  decide +kernel

theorem prefix_3_408 : Lower (block 3 408) 638173 82356 := by
  unfold Lower
  decide +kernel

theorem prefix_3_416 : Lower (block 3 416) 591009 76456 := by
  unfold Lower
  decide +kernel

theorem prefix_3_424 : Lower (block 3 424) 543883 70561 := by
  unfold Lower
  decide +kernel

theorem prefix_3_432 : Lower (block 3 432) 496806 64672 := by
  unfold Lower
  decide +kernel

theorem prefix_3_440 : Lower (block 3 440) 449775 58793 := by
  unfold Lower
  decide +kernel

theorem prefix_4_384 : Lower (block 4 384) 1512749 100098 := by
  exact merge prefix_3_384 prefix_3_392 rfl

theorem prefix_4_400 : Lower (block 4 400) 1323580 88259 := by
  exact merge prefix_3_400 prefix_3_408 rfl

theorem prefix_4_416 : Lower (block 4 416) 1134892 76456 := by
  exact merge prefix_3_416 prefix_3_424 rfl

theorem prefix_4_432 : Lower (block 4 432) 946581 64672 := by
  exact merge prefix_3_432 prefix_3_440 rfl

theorem prefix_5_384 : Lower (block 5 384) 2836329 100098 := by
  exact merge prefix_4_384 prefix_4_400 rfl

theorem prefix_5_416 : Lower (block 5 416) 2081473 76456 := by
  exact merge prefix_4_416 prefix_4_432 rfl

theorem prefix_6_384 : Lower (block 6 384) 4917802 100098 := by
  exact merge prefix_5_384 prefix_5_416 rfl

end PachSelection.Orthant.Disphenoid.Band
