module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_14_0 : decade 14 0 = true := by decide +kernel
theorem slope_14_1 : decade 14 1 = true := by decide +kernel
theorem slope_14_2 : decade 14 2 = true := by decide +kernel
theorem slope_14_3 : decade 14 3 = true := by decide +kernel
theorem slope_14_4 : decade 14 4 = true := by decide +kernel
theorem slope_14_5 : decade 14 5 = true := by decide +kernel
theorem slope_14_6 : decade 14 6 = true := by decide +kernel
theorem slope_14_7 : decade 14 7 = true := by decide +kernel
theorem slope_14_8 : decade 14 8 = true := by decide +kernel
theorem slope_14_9 : decade 14 9 = true := by decide +kernel

theorem checked_row_14 : row 14 = true :=
  row_decades slope_14_0 slope_14_1 slope_14_2 slope_14_3 slope_14_4
    slope_14_5 slope_14_6 slope_14_7 slope_14_8 slope_14_9

end PachSelection.Orthant.Disphenoid.Band
