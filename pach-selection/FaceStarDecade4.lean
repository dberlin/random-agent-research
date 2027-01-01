module

public import FaceStarRows40
public import FaceStarRows42
public import FaceStarRows44
public import FaceStarRows46
public import FaceStarRows48

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_4 : ∀ j < 10, Row (40+j) :=
  ten (f := Row) (i := 40)
    row_40 row_41 row_42 row_43 row_44
    row_45 row_46 row_47 row_48 row_49

end PachSelection.Orthant.Star
