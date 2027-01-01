module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_17_0 : decade 17 0 = true := by decide +kernel
theorem slope_17_1 : decade 17 1 = true := by decide +kernel
theorem slope_17_2 : decade 17 2 = true := by decide +kernel
theorem slope_17_3 : decade 17 3 = true := by decide +kernel
theorem slope_17_4 : decade 17 4 = true := by decide +kernel
theorem slope_17_5 : decade 17 5 = true := by decide +kernel
theorem slope_17_6 : decade 17 6 = true := by decide +kernel
theorem slope_17_7 : decade 17 7 = true := by decide +kernel
theorem slope_17_8 : decade 17 8 = true := by decide +kernel
theorem slope_17_9 : decade 17 9 = true := by decide +kernel

theorem checked_row_17 : row 17 = true :=
  row_decades slope_17_0 slope_17_1 slope_17_2 slope_17_3 slope_17_4
    slope_17_5 slope_17_6 slope_17_7 slope_17_8 slope_17_9

end PachSelection.Orthant.Disphenoid.Band
