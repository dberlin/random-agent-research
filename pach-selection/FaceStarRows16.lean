module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_16_0 : tile 16 0 = true := by decide +kernel
theorem tile_16_1 : tile 16 1 = true := by decide +kernel
theorem tile_16_2 : tile 16 2 = true := by decide +kernel
theorem tile_16_3 : tile 16 3 = true := by decide +kernel
theorem tile_16_4 : tile 16 4 = true := by decide +kernel
theorem tile_16_5 : tile 16 5 = true := by decide +kernel
theorem tile_16_6 : tile 16 6 = true := by decide +kernel
theorem tile_16_7 : tile 16 7 = true := by decide +kernel
theorem tile_16_8 : tile 16 8 = true := by decide +kernel
theorem tile_16_9 : tile 16 9 = true := by decide +kernel
theorem tile_16_10 : tile 16 10 = true := by decide +kernel
theorem tile_16_11 : tile 16 11 = true := by decide +kernel
theorem tile_16_12 : tile 16 12 = true := by decide +kernel
theorem tile_16_13 : tile 16 13 = true := by decide +kernel
theorem tile_16_14 : tile 16 14 = true := by decide +kernel
theorem tile_16_15 : tile 16 15 = true := by decide +kernel

lemma quarter_16_0 : ∀ j < 4, tile 16 (0+j) = true :=
  four (tile 16) 0 tile_16_0 tile_16_1 tile_16_2 tile_16_3

lemma quarter_16_1 : ∀ j < 4, tile 16 (4+j) = true :=
  four (tile 16) 4 tile_16_4 tile_16_5 tile_16_6 tile_16_7

lemma quarter_16_2 : ∀ j < 4, tile 16 (8+j) = true :=
  four (tile 16) 8 tile_16_8 tile_16_9 tile_16_10 tile_16_11

lemma quarter_16_3 : ∀ j < 4, tile 16 (12+j) = true :=
  four (tile 16) 12 tile_16_12 tile_16_13 tile_16_14 tile_16_15

theorem row_16 : Row 16 :=
  sixteen (tile 16) quarter_16_0 quarter_16_1 quarter_16_2 quarter_16_3

theorem tile_17_0 : tile 17 0 = true := by decide +kernel
theorem tile_17_1 : tile 17 1 = true := by decide +kernel
theorem tile_17_2 : tile 17 2 = true := by decide +kernel
theorem tile_17_3 : tile 17 3 = true := by decide +kernel
theorem tile_17_4 : tile 17 4 = true := by decide +kernel
theorem tile_17_5 : tile 17 5 = true := by decide +kernel
theorem tile_17_6 : tile 17 6 = true := by decide +kernel
theorem tile_17_7 : tile 17 7 = true := by decide +kernel
theorem tile_17_8 : tile 17 8 = true := by decide +kernel
theorem tile_17_9 : tile 17 9 = true := by decide +kernel
theorem tile_17_10 : tile 17 10 = true := by decide +kernel
theorem tile_17_11 : tile 17 11 = true := by decide +kernel
theorem tile_17_12 : tile 17 12 = true := by decide +kernel
theorem tile_17_13 : tile 17 13 = true := by decide +kernel
theorem tile_17_14 : tile 17 14 = true := by decide +kernel
theorem tile_17_15 : tile 17 15 = true := by decide +kernel

lemma quarter_17_0 : ∀ j < 4, tile 17 (0+j) = true :=
  four (tile 17) 0 tile_17_0 tile_17_1 tile_17_2 tile_17_3

lemma quarter_17_1 : ∀ j < 4, tile 17 (4+j) = true :=
  four (tile 17) 4 tile_17_4 tile_17_5 tile_17_6 tile_17_7

lemma quarter_17_2 : ∀ j < 4, tile 17 (8+j) = true :=
  four (tile 17) 8 tile_17_8 tile_17_9 tile_17_10 tile_17_11

lemma quarter_17_3 : ∀ j < 4, tile 17 (12+j) = true :=
  four (tile 17) 12 tile_17_12 tile_17_13 tile_17_14 tile_17_15

theorem row_17 : Row 17 :=
  sixteen (tile 17) quarter_17_0 quarter_17_1 quarter_17_2 quarter_17_3

end PachSelection.Orthant.Star
