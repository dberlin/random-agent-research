module

public import FaceStarRows90
public import FaceStarRows92
public import FaceStarRows94
public import FaceStarRows96
public import FaceStarRows98

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_9 : ∀ j < 10, Row (90+j) :=
  ten (f := Row) (i := 90)
    row_90 row_91 row_92 row_93 row_94
    row_95 row_96 row_97 row_98 row_99

end PachSelection.Orthant.Star
