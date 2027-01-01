module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_3_0 : decade 3 0 = true := by decide +kernel
theorem slope_3_1 : decade 3 1 = true := by decide +kernel
theorem slope_3_2 : decade 3 2 = true := by decide +kernel
theorem slope_3_3 : decade 3 3 = true := by decide +kernel
theorem slope_3_4 : decade 3 4 = true := by decide +kernel
theorem slope_3_5 : decade 3 5 = true := by decide +kernel
theorem slope_3_6 : decade 3 6 = true := by decide +kernel
theorem slope_3_7 : decade 3 7 = true := by decide +kernel
theorem slope_3_8 : decade 3 8 = true := by decide +kernel
theorem slope_3_9 : decade 3 9 = true := by decide +kernel

theorem checked_row_3 : row 3 = true :=
  row_decades slope_3_0 slope_3_1 slope_3_2 slope_3_3 slope_3_4
    slope_3_5 slope_3_6 slope_3_7 slope_3_8 slope_3_9

end PachSelection.Orthant.Disphenoid.Band
