module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_8_0 : tile 8 0 = true := by decide +kernel
theorem tile_8_1 : tile 8 1 = true := by decide +kernel
theorem tile_8_2 : tile 8 2 = true := by decide +kernel
theorem tile_8_3 : tile 8 3 = true := by decide +kernel
theorem tile_8_4 : tile 8 4 = true := by decide +kernel
theorem tile_8_5 : tile 8 5 = true := by decide +kernel
theorem tile_8_6 : tile 8 6 = true := by decide +kernel
theorem tile_8_7 : tile 8 7 = true := by decide +kernel
theorem tile_8_8 : tile 8 8 = true := by decide +kernel
theorem tile_8_9 : tile 8 9 = true := by decide +kernel
theorem tile_8_10 : tile 8 10 = true := by decide +kernel
theorem tile_8_11 : tile 8 11 = true := by decide +kernel
theorem tile_8_12 : tile 8 12 = true := by decide +kernel
theorem tile_8_13 : tile 8 13 = true := by decide +kernel
theorem tile_8_14 : tile 8 14 = true := by decide +kernel
theorem tile_8_15 : tile 8 15 = true := by decide +kernel

lemma quarter_8_0 : ∀ j < 4, tile 8 (0+j) = true :=
  four (tile 8) 0 tile_8_0 tile_8_1 tile_8_2 tile_8_3

lemma quarter_8_1 : ∀ j < 4, tile 8 (4+j) = true :=
  four (tile 8) 4 tile_8_4 tile_8_5 tile_8_6 tile_8_7

lemma quarter_8_2 : ∀ j < 4, tile 8 (8+j) = true :=
  four (tile 8) 8 tile_8_8 tile_8_9 tile_8_10 tile_8_11

lemma quarter_8_3 : ∀ j < 4, tile 8 (12+j) = true :=
  four (tile 8) 12 tile_8_12 tile_8_13 tile_8_14 tile_8_15

theorem row_8 : Row 8 :=
  sixteen (tile 8) quarter_8_0 quarter_8_1 quarter_8_2 quarter_8_3

theorem tile_9_0 : tile 9 0 = true := by decide +kernel
theorem tile_9_1 : tile 9 1 = true := by decide +kernel
theorem tile_9_2 : tile 9 2 = true := by decide +kernel
theorem tile_9_3 : tile 9 3 = true := by decide +kernel
theorem tile_9_4 : tile 9 4 = true := by decide +kernel
theorem tile_9_5 : tile 9 5 = true := by decide +kernel
theorem tile_9_6 : tile 9 6 = true := by decide +kernel
theorem tile_9_7 : tile 9 7 = true := by decide +kernel
theorem tile_9_8 : tile 9 8 = true := by decide +kernel
theorem tile_9_9 : tile 9 9 = true := by decide +kernel
theorem tile_9_10 : tile 9 10 = true := by decide +kernel
theorem tile_9_11 : tile 9 11 = true := by decide +kernel
theorem tile_9_12 : tile 9 12 = true := by decide +kernel
theorem tile_9_13 : tile 9 13 = true := by decide +kernel
theorem tile_9_14 : tile 9 14 = true := by decide +kernel
theorem tile_9_15 : tile 9 15 = true := by decide +kernel

lemma quarter_9_0 : ∀ j < 4, tile 9 (0+j) = true :=
  four (tile 9) 0 tile_9_0 tile_9_1 tile_9_2 tile_9_3

lemma quarter_9_1 : ∀ j < 4, tile 9 (4+j) = true :=
  four (tile 9) 4 tile_9_4 tile_9_5 tile_9_6 tile_9_7

lemma quarter_9_2 : ∀ j < 4, tile 9 (8+j) = true :=
  four (tile 9) 8 tile_9_8 tile_9_9 tile_9_10 tile_9_11

lemma quarter_9_3 : ∀ j < 4, tile 9 (12+j) = true :=
  four (tile 9) 12 tile_9_12 tile_9_13 tile_9_14 tile_9_15

theorem row_9 : Row 9 :=
  sixteen (tile 9) quarter_9_0 quarter_9_1 quarter_9_2 quarter_9_3

end PachSelection.Orthant.Star
