module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_4_0 : decade 4 0 = true := by decide +kernel
theorem slope_4_1 : decade 4 1 = true := by decide +kernel
theorem slope_4_2 : decade 4 2 = true := by decide +kernel
theorem slope_4_3 : decade 4 3 = true := by decide +kernel
theorem slope_4_4 : decade 4 4 = true := by decide +kernel
theorem slope_4_5 : decade 4 5 = true := by decide +kernel
theorem slope_4_6 : decade 4 6 = true := by decide +kernel
theorem slope_4_7 : decade 4 7 = true := by decide +kernel
theorem slope_4_8 : decade 4 8 = true := by decide +kernel
theorem slope_4_9 : decade 4 9 = true := by decide +kernel

theorem checked_row_4 : row 4 = true :=
  row_decades slope_4_0 slope_4_1 slope_4_2 slope_4_3 slope_4_4
    slope_4_5 slope_4_6 slope_4_7 slope_4_8 slope_4_9

end PachSelection.Orthant.Disphenoid.Band
