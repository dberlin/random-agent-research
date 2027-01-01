module

public import FaceStarRows70
public import FaceStarRows72
public import FaceStarRows74
public import FaceStarRows76
public import FaceStarRows78

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_7 : ∀ j < 10, Row (70+j) :=
  ten (f := Row) (i := 70)
    row_70 row_71 row_72 row_73 row_74
    row_75 row_76 row_77 row_78 row_79

end PachSelection.Orthant.Star
