module

public import FaceStarRows00
public import FaceStarRows02
public import FaceStarRows04
public import FaceStarRows06
public import FaceStarRows08

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_0 : ∀ j < 10, Row (0+j) :=
  ten (f := Row) (i := 0)
    row_0 row_1 row_2 row_3 row_4
    row_5 row_6 row_7 row_8 row_9

end PachSelection.Orthant.Star
