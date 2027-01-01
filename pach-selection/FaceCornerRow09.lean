module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_9_0 : decade 9 0 = true := by decide +kernel
theorem slope_9_1 : decade 9 1 = true := by decide +kernel
theorem slope_9_2 : decade 9 2 = true := by decide +kernel
theorem slope_9_3 : decade 9 3 = true := by decide +kernel
theorem slope_9_4 : decade 9 4 = true := by decide +kernel
theorem slope_9_5 : decade 9 5 = true := by decide +kernel
theorem slope_9_6 : decade 9 6 = true := by decide +kernel
theorem slope_9_7 : decade 9 7 = true := by decide +kernel
theorem slope_9_8 : decade 9 8 = true := by decide +kernel
theorem slope_9_9 : decade 9 9 = true := by decide +kernel

theorem checked_row_9 : row 9 = true :=
  row_decades slope_9_0 slope_9_1 slope_9_2 slope_9_3 slope_9_4
    slope_9_5 slope_9_6 slope_9_7 slope_9_8 slope_9_9

end PachSelection.Orthant.Disphenoid.Band
