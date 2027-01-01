module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_10_0 : decade 10 0 = true := by decide +kernel
theorem slope_10_1 : decade 10 1 = true := by decide +kernel
theorem slope_10_2 : decade 10 2 = true := by decide +kernel
theorem slope_10_3 : decade 10 3 = true := by decide +kernel
theorem slope_10_4 : decade 10 4 = true := by decide +kernel
theorem slope_10_5 : decade 10 5 = true := by decide +kernel
theorem slope_10_6 : decade 10 6 = true := by decide +kernel
theorem slope_10_7 : decade 10 7 = true := by decide +kernel
theorem slope_10_8 : decade 10 8 = true := by decide +kernel
theorem slope_10_9 : decade 10 9 = true := by decide +kernel

theorem checked_row_10 : row 10 = true :=
  row_decades slope_10_0 slope_10_1 slope_10_2 slope_10_3 slope_10_4
    slope_10_5 slope_10_6 slope_10_7 slope_10_8 slope_10_9

end PachSelection.Orthant.Disphenoid.Band
