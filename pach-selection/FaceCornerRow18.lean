module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_18_0 : decade 18 0 = true := by decide +kernel
theorem slope_18_1 : decade 18 1 = true := by decide +kernel
theorem slope_18_2 : decade 18 2 = true := by decide +kernel
theorem slope_18_3 : decade 18 3 = true := by decide +kernel
theorem slope_18_4 : decade 18 4 = true := by decide +kernel
theorem slope_18_5 : decade 18 5 = true := by decide +kernel
theorem slope_18_6 : decade 18 6 = true := by decide +kernel
theorem slope_18_7 : decade 18 7 = true := by decide +kernel
theorem slope_18_8 : decade 18 8 = true := by decide +kernel
theorem slope_18_9 : decade 18 9 = true := by decide +kernel

theorem checked_row_18 : row 18 = true :=
  row_decades slope_18_0 slope_18_1 slope_18_2 slope_18_3 slope_18_4
    slope_18_5 slope_18_6 slope_18_7 slope_18_8 slope_18_9

end PachSelection.Orthant.Disphenoid.Band
