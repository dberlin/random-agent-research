module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_15_0 : decade 15 0 = true := by decide +kernel
theorem slope_15_1 : decade 15 1 = true := by decide +kernel
theorem slope_15_2 : decade 15 2 = true := by decide +kernel
theorem slope_15_3 : decade 15 3 = true := by decide +kernel
theorem slope_15_4 : decade 15 4 = true := by decide +kernel
theorem slope_15_5 : decade 15 5 = true := by decide +kernel
theorem slope_15_6 : decade 15 6 = true := by decide +kernel
theorem slope_15_7 : decade 15 7 = true := by decide +kernel
theorem slope_15_8 : decade 15 8 = true := by decide +kernel
theorem slope_15_9 : decade 15 9 = true := by decide +kernel

theorem checked_row_15 : row 15 = true :=
  row_decades slope_15_0 slope_15_1 slope_15_2 slope_15_3 slope_15_4
    slope_15_5 slope_15_6 slope_15_7 slope_15_8 slope_15_9

end PachSelection.Orthant.Disphenoid.Band
