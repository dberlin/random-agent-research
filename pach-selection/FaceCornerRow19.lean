module

public import FaceCornerAssemble

@[expose] public section
namespace PachSelection.Orthant.Disphenoid.Band

theorem slope_19_0 : decade 19 0 = true := by decide +kernel
theorem slope_19_1 : decade 19 1 = true := by decide +kernel
theorem slope_19_2 : decade 19 2 = true := by decide +kernel
theorem slope_19_3 : decade 19 3 = true := by decide +kernel
theorem slope_19_4 : decade 19 4 = true := by decide +kernel
theorem slope_19_5 : decade 19 5 = true := by decide +kernel
theorem slope_19_6 : decade 19 6 = true := by decide +kernel
theorem slope_19_7 : decade 19 7 = true := by decide +kernel
theorem slope_19_8 : decade 19 8 = true := by decide +kernel
theorem slope_19_9 : decade 19 9 = true := by decide +kernel

theorem checked_row_19 : row 19 = true :=
  row_decades slope_19_0 slope_19_1 slope_19_2 slope_19_3 slope_19_4
    slope_19_5 slope_19_6 slope_19_7 slope_19_8 slope_19_9

end PachSelection.Orthant.Disphenoid.Band
