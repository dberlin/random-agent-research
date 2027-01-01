module

public import FaceStarRows30
public import FaceStarRows32
public import FaceStarRows34
public import FaceStarRows36
public import FaceStarRows38

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_3 : ∀ j < 10, Row (30+j) :=
  ten (f := Row) (i := 30)
    row_30 row_31 row_32 row_33 row_34
    row_35 row_36 row_37 row_38 row_39

end PachSelection.Orthant.Star
