module

public import FaceStarRows80
public import FaceStarRows82
public import FaceStarRows84
public import FaceStarRows86
public import FaceStarRows88

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_8 : ∀ j < 10, Row (80+j) :=
  ten (f := Row) (i := 80)
    row_80 row_81 row_82 row_83 row_84
    row_85 row_86 row_87 row_88 row_89

end PachSelection.Orthant.Star
