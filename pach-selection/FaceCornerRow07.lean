module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_7_0 : decade 7 0 = true := by decide +kernel
theorem slope_7_1 : decade 7 1 = true := by decide +kernel
theorem slope_7_2 : decade 7 2 = true := by decide +kernel
theorem slope_7_3 : decade 7 3 = true := by decide +kernel
theorem slope_7_4 : decade 7 4 = true := by decide +kernel
theorem slope_7_5 : decade 7 5 = true := by decide +kernel
theorem slope_7_6 : decade 7 6 = true := by decide +kernel
theorem slope_7_7 : decade 7 7 = true := by decide +kernel
theorem slope_7_8 : decade 7 8 = true := by decide +kernel
theorem slope_7_9 : decade 7 9 = true := by decide +kernel

theorem checked_row_7 : row 7 = true :=
  row_decades slope_7_0 slope_7_1 slope_7_2 slope_7_3 slope_7_4
    slope_7_5 slope_7_6 slope_7_7 slope_7_8 slope_7_9

end PachSelection.Orthant.Disphenoid.Band
