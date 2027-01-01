module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_5_0 : decade 5 0 = true := by decide +kernel
theorem slope_5_1 : decade 5 1 = true := by decide +kernel
theorem slope_5_2 : decade 5 2 = true := by decide +kernel
theorem slope_5_3 : decade 5 3 = true := by decide +kernel
theorem slope_5_4 : decade 5 4 = true := by decide +kernel
theorem slope_5_5 : decade 5 5 = true := by decide +kernel
theorem slope_5_6 : decade 5 6 = true := by decide +kernel
theorem slope_5_7 : decade 5 7 = true := by decide +kernel
theorem slope_5_8 : decade 5 8 = true := by decide +kernel
theorem slope_5_9 : decade 5 9 = true := by decide +kernel

theorem checked_row_5 : row 5 = true :=
  row_decades slope_5_0 slope_5_1 slope_5_2 slope_5_3 slope_5_4
    slope_5_5 slope_5_6 slope_5_7 slope_5_8 slope_5_9

end PachSelection.Orthant.Disphenoid.Band
