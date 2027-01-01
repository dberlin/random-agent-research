module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_13_0 : decade 13 0 = true := by decide +kernel
theorem slope_13_1 : decade 13 1 = true := by decide +kernel
theorem slope_13_2 : decade 13 2 = true := by decide +kernel
theorem slope_13_3 : decade 13 3 = true := by decide +kernel
theorem slope_13_4 : decade 13 4 = true := by decide +kernel
theorem slope_13_5 : decade 13 5 = true := by decide +kernel
theorem slope_13_6 : decade 13 6 = true := by decide +kernel
theorem slope_13_7 : decade 13 7 = true := by decide +kernel
theorem slope_13_8 : decade 13 8 = true := by decide +kernel
theorem slope_13_9 : decade 13 9 = true := by decide +kernel

theorem checked_row_13 : row 13 = true :=
  row_decades slope_13_0 slope_13_1 slope_13_2 slope_13_3 slope_13_4
    slope_13_5 slope_13_6 slope_13_7 slope_13_8 slope_13_9

end PachSelection.Orthant.Disphenoid.Band
