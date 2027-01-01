module

public import FaceCornerFirst

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_0_1 : decade 0 1 = true := by decide +kernel
theorem slope_0_2 : decade 0 2 = true := by decide +kernel
theorem slope_0_3 : decade 0 3 = true := by decide +kernel
theorem slope_0_4 : decade 0 4 = true := by decide +kernel
theorem slope_0_5 : decade 0 5 = true := by decide +kernel
theorem slope_0_6 : decade 0 6 = true := by decide +kernel
theorem slope_0_7 : decade 0 7 = true := by decide +kernel
theorem slope_0_8 : decade 0 8 = true := by decide +kernel
theorem slope_0_9 : decade 0 9 = true := by decide +kernel

theorem checked_row_0 : row 0 = true :=
  row_decades slope_0_0 slope_0_1 slope_0_2 slope_0_3 slope_0_4
    slope_0_5 slope_0_6 slope_0_7 slope_0_8 slope_0_9

end PachSelection.Orthant.Disphenoid.Band
