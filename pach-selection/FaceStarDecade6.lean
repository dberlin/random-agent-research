module

public import FaceStarRows60
public import FaceStarRows62
public import FaceStarRows64
public import FaceStarRows66
public import FaceStarRows68

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_6 : ∀ j < 10, Row (60+j) :=
  ten (f := Row) (i := 60)
    row_60 row_61 row_62 row_63 row_64
    row_65 row_66 row_67 row_68 row_69

end PachSelection.Orthant.Star
