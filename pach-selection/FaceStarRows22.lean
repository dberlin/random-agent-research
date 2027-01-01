module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_22_0 : tile 22 0 = true := by decide +kernel
theorem tile_22_1 : tile 22 1 = true := by decide +kernel
theorem tile_22_2 : tile 22 2 = true := by decide +kernel
theorem tile_22_3 : tile 22 3 = true := by decide +kernel
theorem tile_22_4 : tile 22 4 = true := by decide +kernel
theorem tile_22_5 : tile 22 5 = true := by decide +kernel
theorem tile_22_6 : tile 22 6 = true := by decide +kernel
theorem tile_22_7 : tile 22 7 = true := by decide +kernel
theorem tile_22_8 : tile 22 8 = true := by decide +kernel
theorem tile_22_9 : tile 22 9 = true := by decide +kernel
theorem tile_22_10 : tile 22 10 = true := by decide +kernel
theorem tile_22_11 : tile 22 11 = true := by decide +kernel
theorem tile_22_12 : tile 22 12 = true := by decide +kernel
theorem tile_22_13 : tile 22 13 = true := by decide +kernel
theorem tile_22_14 : tile 22 14 = true := by decide +kernel
theorem tile_22_15 : tile 22 15 = true := by decide +kernel

lemma quarter_22_0 : ∀ j < 4, tile 22 (0+j) = true :=
  four (tile 22) 0 tile_22_0 tile_22_1 tile_22_2 tile_22_3

lemma quarter_22_1 : ∀ j < 4, tile 22 (4+j) = true :=
  four (tile 22) 4 tile_22_4 tile_22_5 tile_22_6 tile_22_7

lemma quarter_22_2 : ∀ j < 4, tile 22 (8+j) = true :=
  four (tile 22) 8 tile_22_8 tile_22_9 tile_22_10 tile_22_11

lemma quarter_22_3 : ∀ j < 4, tile 22 (12+j) = true :=
  four (tile 22) 12 tile_22_12 tile_22_13 tile_22_14 tile_22_15

theorem row_22 : Row 22 :=
  sixteen (tile 22) quarter_22_0 quarter_22_1 quarter_22_2 quarter_22_3

theorem tile_23_0 : tile 23 0 = true := by decide +kernel
theorem tile_23_1 : tile 23 1 = true := by decide +kernel
theorem tile_23_2 : tile 23 2 = true := by decide +kernel
theorem tile_23_3 : tile 23 3 = true := by decide +kernel
theorem tile_23_4 : tile 23 4 = true := by decide +kernel
theorem tile_23_5 : tile 23 5 = true := by decide +kernel
theorem tile_23_6 : tile 23 6 = true := by decide +kernel
theorem tile_23_7 : tile 23 7 = true := by decide +kernel
theorem tile_23_8 : tile 23 8 = true := by decide +kernel
theorem tile_23_9 : tile 23 9 = true := by decide +kernel
theorem tile_23_10 : tile 23 10 = true := by decide +kernel
theorem tile_23_11 : tile 23 11 = true := by decide +kernel
theorem tile_23_12 : tile 23 12 = true := by decide +kernel
theorem tile_23_13 : tile 23 13 = true := by decide +kernel
theorem tile_23_14 : tile 23 14 = true := by decide +kernel
theorem tile_23_15 : tile 23 15 = true := by decide +kernel

lemma quarter_23_0 : ∀ j < 4, tile 23 (0+j) = true :=
  four (tile 23) 0 tile_23_0 tile_23_1 tile_23_2 tile_23_3

lemma quarter_23_1 : ∀ j < 4, tile 23 (4+j) = true :=
  four (tile 23) 4 tile_23_4 tile_23_5 tile_23_6 tile_23_7

lemma quarter_23_2 : ∀ j < 4, tile 23 (8+j) = true :=
  four (tile 23) 8 tile_23_8 tile_23_9 tile_23_10 tile_23_11

lemma quarter_23_3 : ∀ j < 4, tile 23 (12+j) = true :=
  four (tile 23) 12 tile_23_12 tile_23_13 tile_23_14 tile_23_15

theorem row_23 : Row 23 :=
  sixteen (tile 23) quarter_23_0 quarter_23_1 quarter_23_2 quarter_23_3

end PachSelection.Orthant.Star
