module

public import FaceStarRows10
public import FaceStarRows12
public import FaceStarRows14
public import FaceStarRows16
public import FaceStarRows18

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_1 : ∀ j < 10, Row (10+j) :=
  ten (f := Row) (i := 10)
    row_10 row_11 row_12 row_13 row_14
    row_15 row_16 row_17 row_18 row_19

end PachSelection.Orthant.Star
