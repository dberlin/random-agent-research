module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_2_0 : decade 2 0 = true := by decide +kernel
theorem slope_2_1 : decade 2 1 = true := by decide +kernel
theorem slope_2_2 : decade 2 2 = true := by decide +kernel
theorem slope_2_3 : decade 2 3 = true := by decide +kernel
theorem slope_2_4 : decade 2 4 = true := by decide +kernel
theorem slope_2_5 : decade 2 5 = true := by decide +kernel
theorem slope_2_6 : decade 2 6 = true := by decide +kernel
theorem slope_2_7 : decade 2 7 = true := by decide +kernel
theorem slope_2_8 : decade 2 8 = true := by decide +kernel
theorem slope_2_9 : decade 2 9 = true := by decide +kernel

theorem checked_row_2 : row 2 = true :=
  row_decades slope_2_0 slope_2_1 slope_2_2 slope_2_3 slope_2_4
    slope_2_5 slope_2_6 slope_2_7 slope_2_8 slope_2_9

end PachSelection.Orthant.Disphenoid.Band
