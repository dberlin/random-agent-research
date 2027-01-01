module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_20_0 : tile 20 0 = true := by decide +kernel
theorem tile_20_1 : tile 20 1 = true := by decide +kernel
theorem tile_20_2 : tile 20 2 = true := by decide +kernel
theorem tile_20_3 : tile 20 3 = true := by decide +kernel
theorem tile_20_4 : tile 20 4 = true := by decide +kernel
theorem tile_20_5 : tile 20 5 = true := by decide +kernel
theorem tile_20_6 : tile 20 6 = true := by decide +kernel
theorem tile_20_7 : tile 20 7 = true := by decide +kernel
theorem tile_20_8 : tile 20 8 = true := by decide +kernel
theorem tile_20_9 : tile 20 9 = true := by decide +kernel
theorem tile_20_10 : tile 20 10 = true := by decide +kernel
theorem tile_20_11 : tile 20 11 = true := by decide +kernel
theorem tile_20_12 : tile 20 12 = true := by decide +kernel
theorem tile_20_13 : tile 20 13 = true := by decide +kernel
theorem tile_20_14 : tile 20 14 = true := by decide +kernel
theorem tile_20_15 : tile 20 15 = true := by decide +kernel

lemma quarter_20_0 : ∀ j < 4, tile 20 (0+j) = true :=
  four (tile 20) 0 tile_20_0 tile_20_1 tile_20_2 tile_20_3

lemma quarter_20_1 : ∀ j < 4, tile 20 (4+j) = true :=
  four (tile 20) 4 tile_20_4 tile_20_5 tile_20_6 tile_20_7

lemma quarter_20_2 : ∀ j < 4, tile 20 (8+j) = true :=
  four (tile 20) 8 tile_20_8 tile_20_9 tile_20_10 tile_20_11

lemma quarter_20_3 : ∀ j < 4, tile 20 (12+j) = true :=
  four (tile 20) 12 tile_20_12 tile_20_13 tile_20_14 tile_20_15

theorem row_20 : Row 20 :=
  sixteen (tile 20) quarter_20_0 quarter_20_1 quarter_20_2 quarter_20_3

theorem tile_21_0 : tile 21 0 = true := by decide +kernel
theorem tile_21_1 : tile 21 1 = true := by decide +kernel
theorem tile_21_2 : tile 21 2 = true := by decide +kernel
theorem tile_21_3 : tile 21 3 = true := by decide +kernel
theorem tile_21_4 : tile 21 4 = true := by decide +kernel
theorem tile_21_5 : tile 21 5 = true := by decide +kernel
theorem tile_21_6 : tile 21 6 = true := by decide +kernel
theorem tile_21_7 : tile 21 7 = true := by decide +kernel
theorem tile_21_8 : tile 21 8 = true := by decide +kernel
theorem tile_21_9 : tile 21 9 = true := by decide +kernel
theorem tile_21_10 : tile 21 10 = true := by decide +kernel
theorem tile_21_11 : tile 21 11 = true := by decide +kernel
theorem tile_21_12 : tile 21 12 = true := by decide +kernel
theorem tile_21_13 : tile 21 13 = true := by decide +kernel
theorem tile_21_14 : tile 21 14 = true := by decide +kernel
theorem tile_21_15 : tile 21 15 = true := by decide +kernel

lemma quarter_21_0 : ∀ j < 4, tile 21 (0+j) = true :=
  four (tile 21) 0 tile_21_0 tile_21_1 tile_21_2 tile_21_3

lemma quarter_21_1 : ∀ j < 4, tile 21 (4+j) = true :=
  four (tile 21) 4 tile_21_4 tile_21_5 tile_21_6 tile_21_7

lemma quarter_21_2 : ∀ j < 4, tile 21 (8+j) = true :=
  four (tile 21) 8 tile_21_8 tile_21_9 tile_21_10 tile_21_11

lemma quarter_21_3 : ∀ j < 4, tile 21 (12+j) = true :=
  four (tile 21) 12 tile_21_12 tile_21_13 tile_21_14 tile_21_15

theorem row_21 : Row 21 :=
  sixteen (tile 21) quarter_21_0 quarter_21_1 quarter_21_2 quarter_21_3

end PachSelection.Orthant.Star
