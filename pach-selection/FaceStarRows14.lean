module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_14_0 : tile 14 0 = true := by decide +kernel
theorem tile_14_1 : tile 14 1 = true := by decide +kernel
theorem tile_14_2 : tile 14 2 = true := by decide +kernel
theorem tile_14_3 : tile 14 3 = true := by decide +kernel
theorem tile_14_4 : tile 14 4 = true := by decide +kernel
theorem tile_14_5 : tile 14 5 = true := by decide +kernel
theorem tile_14_6 : tile 14 6 = true := by decide +kernel
theorem tile_14_7 : tile 14 7 = true := by decide +kernel
theorem tile_14_8 : tile 14 8 = true := by decide +kernel
theorem tile_14_9 : tile 14 9 = true := by decide +kernel
theorem tile_14_10 : tile 14 10 = true := by decide +kernel
theorem tile_14_11 : tile 14 11 = true := by decide +kernel
theorem tile_14_12 : tile 14 12 = true := by decide +kernel
theorem tile_14_13 : tile 14 13 = true := by decide +kernel
theorem tile_14_14 : tile 14 14 = true := by decide +kernel
theorem tile_14_15 : tile 14 15 = true := by decide +kernel

lemma quarter_14_0 : ∀ j < 4, tile 14 (0+j) = true :=
  four (tile 14) 0 tile_14_0 tile_14_1 tile_14_2 tile_14_3

lemma quarter_14_1 : ∀ j < 4, tile 14 (4+j) = true :=
  four (tile 14) 4 tile_14_4 tile_14_5 tile_14_6 tile_14_7

lemma quarter_14_2 : ∀ j < 4, tile 14 (8+j) = true :=
  four (tile 14) 8 tile_14_8 tile_14_9 tile_14_10 tile_14_11

lemma quarter_14_3 : ∀ j < 4, tile 14 (12+j) = true :=
  four (tile 14) 12 tile_14_12 tile_14_13 tile_14_14 tile_14_15

theorem row_14 : Row 14 :=
  sixteen (tile 14) quarter_14_0 quarter_14_1 quarter_14_2 quarter_14_3

theorem tile_15_0 : tile 15 0 = true := by decide +kernel
theorem tile_15_1 : tile 15 1 = true := by decide +kernel
theorem tile_15_2 : tile 15 2 = true := by decide +kernel
theorem tile_15_3 : tile 15 3 = true := by decide +kernel
theorem tile_15_4 : tile 15 4 = true := by decide +kernel
theorem tile_15_5 : tile 15 5 = true := by decide +kernel
theorem tile_15_6 : tile 15 6 = true := by decide +kernel
theorem tile_15_7 : tile 15 7 = true := by decide +kernel
theorem tile_15_8 : tile 15 8 = true := by decide +kernel
theorem tile_15_9 : tile 15 9 = true := by decide +kernel
theorem tile_15_10 : tile 15 10 = true := by decide +kernel
theorem tile_15_11 : tile 15 11 = true := by decide +kernel
theorem tile_15_12 : tile 15 12 = true := by decide +kernel
theorem tile_15_13 : tile 15 13 = true := by decide +kernel
theorem tile_15_14 : tile 15 14 = true := by decide +kernel
theorem tile_15_15 : tile 15 15 = true := by decide +kernel

lemma quarter_15_0 : ∀ j < 4, tile 15 (0+j) = true :=
  four (tile 15) 0 tile_15_0 tile_15_1 tile_15_2 tile_15_3

lemma quarter_15_1 : ∀ j < 4, tile 15 (4+j) = true :=
  four (tile 15) 4 tile_15_4 tile_15_5 tile_15_6 tile_15_7

lemma quarter_15_2 : ∀ j < 4, tile 15 (8+j) = true :=
  four (tile 15) 8 tile_15_8 tile_15_9 tile_15_10 tile_15_11

lemma quarter_15_3 : ∀ j < 4, tile 15 (12+j) = true :=
  four (tile 15) 12 tile_15_12 tile_15_13 tile_15_14 tile_15_15

theorem row_15 : Row 15 :=
  sixteen (tile 15) quarter_15_0 quarter_15_1 quarter_15_2 quarter_15_3

end PachSelection.Orthant.Star
