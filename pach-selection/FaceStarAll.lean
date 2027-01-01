module

public import FaceStarDecade0
public import FaceStarDecade1
public import FaceStarDecade2
public import FaceStarDecade3
public import FaceStarDecade4
public import FaceStarDecade5
public import FaceStarDecade6
public import FaceStarDecade7
public import FaceStarDecade8
public import FaceStarDecade9

@[expose] public section
namespace PachSelection.Orthant.Star

theorem verified_rows : ∀ i < 100, Row i := by
  apply hundred Row
  simpa only [zero_add] using ten (f := fun i => ∀ j < 10, Row (10*i+j)) (i := 0)
    decade_0 decade_1 decade_2 decade_3 decade_4
    decade_5 decade_6 decade_7 decade_8 decade_9

end PachSelection.Orthant.Star
