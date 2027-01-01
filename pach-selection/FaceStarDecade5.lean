module

public import FaceStarRows50
public import FaceStarRows52
public import FaceStarRows54
public import FaceStarRows56
public import FaceStarRows58

@[expose] public section
namespace PachSelection.Orthant.Star

theorem decade_5 : ∀ j < 10, Row (50+j) :=
  ten (f := Row) (i := 50)
    row_50 row_51 row_52 row_53 row_54
    row_55 row_56 row_57 row_58 row_59

end PachSelection.Orthant.Star
