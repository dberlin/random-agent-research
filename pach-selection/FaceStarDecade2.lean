module

public import FaceStarRows20
public import FaceStarRows22
public import FaceStarRows24
public import FaceStarRows26
public import FaceStarRows28

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_2 : ∀ j < 10, Row (20+j) :=
  ten (f := Row) (i := 20)
    row_20 row_21 row_22 row_23 row_24
    row_25 row_26 row_27 row_28 row_29

end PachSelection.Orthant.Star
