module

public import FaceCornerRow00
public import FaceCornerRow01
public import FaceCornerRow02
public import FaceCornerRow03
public import FaceCornerRow04
public import FaceCornerRow05
public import FaceCornerRow06
public import FaceCornerRow07
public import FaceCornerRow08
public import FaceCornerRow09
public import FaceCornerRow10
public import FaceCornerRow11
public import FaceCornerRow12
public import FaceCornerRow13
public import FaceCornerRow14
public import FaceCornerRow15
public import FaceCornerRow16
public import FaceCornerRow17
public import FaceCornerRow18
public import FaceCornerRow19

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem all_rows : ∀ i < 20, row i = true := by
  intro i hi
  interval_cases i
  · exact checked_row_0
  · exact checked_row_1
  · exact checked_row_2
  · exact checked_row_3
  · exact checked_row_4
  · exact checked_row_5
  · exact checked_row_6
  · exact checked_row_7
  · exact checked_row_8
  · exact checked_row_9
  · exact checked_row_10
  · exact checked_row_11
  · exact checked_row_12
  · exact checked_row_13
  · exact checked_row_14
  · exact checked_row_15
  · exact checked_row_16
  · exact checked_row_17
  · exact checked_row_18
  · exact checked_row_19

end PachSelection.Orthant.Disphenoid.Band
