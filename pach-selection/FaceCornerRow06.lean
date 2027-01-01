module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_6_0 : decade 6 0 = true := by decide +kernel
theorem slope_6_1 : decade 6 1 = true := by decide +kernel
theorem slope_6_2 : decade 6 2 = true := by decide +kernel
theorem slope_6_3 : decade 6 3 = true := by decide +kernel
theorem slope_6_4 : decade 6 4 = true := by decide +kernel
theorem slope_6_5 : decade 6 5 = true := by decide +kernel
theorem slope_6_6 : decade 6 6 = true := by decide +kernel
theorem slope_6_7 : decade 6 7 = true := by decide +kernel
theorem slope_6_8 : decade 6 8 = true := by decide +kernel
theorem slope_6_9 : decade 6 9 = true := by decide +kernel

theorem checked_row_6 : row 6 = true :=
  row_decades slope_6_0 slope_6_1 slope_6_2 slope_6_3 slope_6_4
    slope_6_5 slope_6_6 slope_6_7 slope_6_8 slope_6_9

end PachSelection.Orthant.Disphenoid.Band
