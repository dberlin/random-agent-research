module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_11_0 : decade 11 0 = true := by decide +kernel
theorem slope_11_1 : decade 11 1 = true := by decide +kernel
theorem slope_11_2 : decade 11 2 = true := by decide +kernel
theorem slope_11_3 : decade 11 3 = true := by decide +kernel
theorem slope_11_4 : decade 11 4 = true := by decide +kernel
theorem slope_11_5 : decade 11 5 = true := by decide +kernel
theorem slope_11_6 : decade 11 6 = true := by decide +kernel
theorem slope_11_7 : decade 11 7 = true := by decide +kernel
theorem slope_11_8 : decade 11 8 = true := by decide +kernel
theorem slope_11_9 : decade 11 9 = true := by decide +kernel

theorem checked_row_11 : row 11 = true :=
  row_decades slope_11_0 slope_11_1 slope_11_2 slope_11_3 slope_11_4
    slope_11_5 slope_11_6 slope_11_7 slope_11_8 slope_11_9

end PachSelection.Orthant.Disphenoid.Band
