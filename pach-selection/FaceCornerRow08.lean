module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_8_0 : decade 8 0 = true := by decide +kernel
theorem slope_8_1 : decade 8 1 = true := by decide +kernel
theorem slope_8_2 : decade 8 2 = true := by decide +kernel
theorem slope_8_3 : decade 8 3 = true := by decide +kernel
theorem slope_8_4 : decade 8 4 = true := by decide +kernel
theorem slope_8_5 : decade 8 5 = true := by decide +kernel
theorem slope_8_6 : decade 8 6 = true := by decide +kernel
theorem slope_8_7 : decade 8 7 = true := by decide +kernel
theorem slope_8_8 : decade 8 8 = true := by decide +kernel
theorem slope_8_9 : decade 8 9 = true := by decide +kernel

theorem checked_row_8 : row 8 = true :=
  row_decades slope_8_0 slope_8_1 slope_8_2 slope_8_3 slope_8_4
    slope_8_5 slope_8_6 slope_8_7 slope_8_8 slope_8_9

end PachSelection.Orthant.Disphenoid.Band
