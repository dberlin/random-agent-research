module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_1_0 : decade 1 0 = true := by decide +kernel
theorem slope_1_1 : decade 1 1 = true := by decide +kernel
theorem slope_1_2 : decade 1 2 = true := by decide +kernel
theorem slope_1_3 : decade 1 3 = true := by decide +kernel
theorem slope_1_4 : decade 1 4 = true := by decide +kernel
theorem slope_1_5 : decade 1 5 = true := by decide +kernel
theorem slope_1_6 : decade 1 6 = true := by decide +kernel
theorem slope_1_7 : decade 1 7 = true := by decide +kernel
theorem slope_1_8 : decade 1 8 = true := by decide +kernel
theorem slope_1_9 : decade 1 9 = true := by decide +kernel

theorem checked_row_1 : row 1 = true :=
  row_decades slope_1_0 slope_1_1 slope_1_2 slope_1_3 slope_1_4
    slope_1_5 slope_1_6 slope_1_7 slope_1_8 slope_1_9

end PachSelection.Orthant.Disphenoid.Band
