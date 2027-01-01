module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_24_0 : tile 24 0 = true := by decide +kernel
theorem tile_24_1 : tile 24 1 = true := by decide +kernel
theorem tile_24_2 : tile 24 2 = true := by decide +kernel
theorem tile_24_3 : tile 24 3 = true := by decide +kernel
theorem tile_24_4 : tile 24 4 = true := by decide +kernel
theorem tile_24_5 : tile 24 5 = true := by decide +kernel
theorem tile_24_6 : tile 24 6 = true := by decide +kernel
theorem tile_24_7 : tile 24 7 = true := by decide +kernel
theorem tile_24_8 : tile 24 8 = true := by decide +kernel
theorem tile_24_9 : tile 24 9 = true := by decide +kernel
theorem tile_24_10 : tile 24 10 = true := by decide +kernel
theorem tile_24_11 : tile 24 11 = true := by decide +kernel
theorem tile_24_12 : tile 24 12 = true := by decide +kernel
theorem tile_24_13 : tile 24 13 = true := by decide +kernel
theorem tile_24_14 : tile 24 14 = true := by decide +kernel
theorem tile_24_15 : tile 24 15 = true := by decide +kernel

lemma quarter_24_0 : ∀ j < 4, tile 24 (0+j) = true :=
  four (tile 24) 0 tile_24_0 tile_24_1 tile_24_2 tile_24_3

lemma quarter_24_1 : ∀ j < 4, tile 24 (4+j) = true :=
  four (tile 24) 4 tile_24_4 tile_24_5 tile_24_6 tile_24_7

lemma quarter_24_2 : ∀ j < 4, tile 24 (8+j) = true :=
  four (tile 24) 8 tile_24_8 tile_24_9 tile_24_10 tile_24_11

lemma quarter_24_3 : ∀ j < 4, tile 24 (12+j) = true :=
  four (tile 24) 12 tile_24_12 tile_24_13 tile_24_14 tile_24_15

theorem row_24 : Row 24 :=
  sixteen (tile 24) quarter_24_0 quarter_24_1 quarter_24_2 quarter_24_3

theorem tile_25_0 : tile 25 0 = true := by decide +kernel
theorem tile_25_1 : tile 25 1 = true := by decide +kernel
theorem tile_25_2 : tile 25 2 = true := by decide +kernel
theorem tile_25_3 : tile 25 3 = true := by decide +kernel
theorem tile_25_4 : tile 25 4 = true := by decide +kernel
theorem tile_25_5 : tile 25 5 = true := by decide +kernel
theorem tile_25_6 : tile 25 6 = true := by decide +kernel
theorem tile_25_7 : tile 25 7 = true := by decide +kernel
theorem tile_25_8 : tile 25 8 = true := by decide +kernel
theorem tile_25_9 : tile 25 9 = true := by decide +kernel
theorem tile_25_10 : tile 25 10 = true := by decide +kernel
theorem tile_25_11 : tile 25 11 = true := by decide +kernel
theorem tile_25_12 : tile 25 12 = true := by decide +kernel
theorem tile_25_13 : tile 25 13 = true := by decide +kernel
theorem tile_25_14 : tile 25 14 = true := by decide +kernel
theorem tile_25_15 : tile 25 15 = true := by decide +kernel

lemma quarter_25_0 : ∀ j < 4, tile 25 (0+j) = true :=
  four (tile 25) 0 tile_25_0 tile_25_1 tile_25_2 tile_25_3

lemma quarter_25_1 : ∀ j < 4, tile 25 (4+j) = true :=
  four (tile 25) 4 tile_25_4 tile_25_5 tile_25_6 tile_25_7

lemma quarter_25_2 : ∀ j < 4, tile 25 (8+j) = true :=
  four (tile 25) 8 tile_25_8 tile_25_9 tile_25_10 tile_25_11

lemma quarter_25_3 : ∀ j < 4, tile 25 (12+j) = true :=
  four (tile 25) 12 tile_25_12 tile_25_13 tile_25_14 tile_25_15

theorem row_25 : Row 25 :=
  sixteen (tile 25) quarter_25_0 quarter_25_1 quarter_25_2 quarter_25_3

end PachSelection.Orthant.Star
