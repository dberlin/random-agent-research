module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_12_0 : decade 12 0 = true := by decide +kernel
theorem slope_12_1 : decade 12 1 = true := by decide +kernel
theorem slope_12_2 : decade 12 2 = true := by decide +kernel
theorem slope_12_3 : decade 12 3 = true := by decide +kernel
theorem slope_12_4 : decade 12 4 = true := by decide +kernel
theorem slope_12_5 : decade 12 5 = true := by decide +kernel
theorem slope_12_6 : decade 12 6 = true := by decide +kernel
theorem slope_12_7 : decade 12 7 = true := by decide +kernel
theorem slope_12_8 : decade 12 8 = true := by decide +kernel
theorem slope_12_9 : decade 12 9 = true := by decide +kernel

theorem checked_row_12 : row 12 = true :=
  row_decades slope_12_0 slope_12_1 slope_12_2 slope_12_3 slope_12_4
    slope_12_5 slope_12_6 slope_12_7 slope_12_8 slope_12_9

end PachSelection.Orthant.Disphenoid.Band
