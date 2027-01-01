module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_16_0 : decade 16 0 = true := by decide +kernel
theorem slope_16_1 : decade 16 1 = true := by decide +kernel
theorem slope_16_2 : decade 16 2 = true := by decide +kernel
theorem slope_16_3 : decade 16 3 = true := by decide +kernel
theorem slope_16_4 : decade 16 4 = true := by decide +kernel
theorem slope_16_5 : decade 16 5 = true := by decide +kernel
theorem slope_16_6 : decade 16 6 = true := by decide +kernel
theorem slope_16_7 : decade 16 7 = true := by decide +kernel
theorem slope_16_8 : decade 16 8 = true := by decide +kernel
theorem slope_16_9 : decade 16 9 = true := by decide +kernel

theorem checked_row_16 : row 16 = true :=
  row_decades slope_16_0 slope_16_1 slope_16_2 slope_16_3 slope_16_4
    slope_16_5 slope_16_6 slope_16_7 slope_16_8 slope_16_9

end PachSelection.Orthant.Disphenoid.Band
