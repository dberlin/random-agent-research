module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_32_0 : tile 32 0 = true := by decide +kernel
theorem tile_32_1 : tile 32 1 = true := by decide +kernel
theorem tile_32_2 : tile 32 2 = true := by decide +kernel
theorem tile_32_3 : tile 32 3 = true := by decide +kernel
theorem tile_32_4 : tile 32 4 = true := by decide +kernel
theorem tile_32_5 : tile 32 5 = true := by decide +kernel
theorem tile_32_6 : tile 32 6 = true := by decide +kernel
theorem tile_32_7 : tile 32 7 = true := by decide +kernel
theorem tile_32_8 : tile 32 8 = true := by decide +kernel
theorem tile_32_9 : tile 32 9 = true := by decide +kernel
theorem tile_32_10 : tile 32 10 = true := by decide +kernel
theorem tile_32_11 : tile 32 11 = true := by decide +kernel
theorem tile_32_12 : tile 32 12 = true := by decide +kernel
theorem tile_32_13 : tile 32 13 = true := by decide +kernel
theorem tile_32_14 : tile 32 14 = true := by decide +kernel
theorem tile_32_15 : tile 32 15 = true := by decide +kernel

lemma quarter_32_0 : ∀ j < 4, tile 32 (0+j) = true :=
  four (tile 32) 0 tile_32_0 tile_32_1 tile_32_2 tile_32_3

lemma quarter_32_1 : ∀ j < 4, tile 32 (4+j) = true :=
  four (tile 32) 4 tile_32_4 tile_32_5 tile_32_6 tile_32_7

lemma quarter_32_2 : ∀ j < 4, tile 32 (8+j) = true :=
  four (tile 32) 8 tile_32_8 tile_32_9 tile_32_10 tile_32_11

lemma quarter_32_3 : ∀ j < 4, tile 32 (12+j) = true :=
  four (tile 32) 12 tile_32_12 tile_32_13 tile_32_14 tile_32_15

theorem row_32 : Row 32 :=
  sixteen (tile 32) quarter_32_0 quarter_32_1 quarter_32_2 quarter_32_3

theorem tile_33_0 : tile 33 0 = true := by decide +kernel
theorem tile_33_1 : tile 33 1 = true := by decide +kernel
theorem tile_33_2 : tile 33 2 = true := by decide +kernel
theorem tile_33_3 : tile 33 3 = true := by decide +kernel
theorem tile_33_4 : tile 33 4 = true := by decide +kernel
theorem tile_33_5 : tile 33 5 = true := by decide +kernel
theorem tile_33_6 : tile 33 6 = true := by decide +kernel
theorem tile_33_7 : tile 33 7 = true := by decide +kernel
theorem tile_33_8 : tile 33 8 = true := by decide +kernel
theorem tile_33_9 : tile 33 9 = true := by decide +kernel
theorem tile_33_10 : tile 33 10 = true := by decide +kernel
theorem tile_33_11 : tile 33 11 = true := by decide +kernel
theorem tile_33_12 : tile 33 12 = true := by decide +kernel
theorem tile_33_13 : tile 33 13 = true := by decide +kernel
theorem tile_33_14 : tile 33 14 = true := by decide +kernel
theorem tile_33_15 : tile 33 15 = true := by decide +kernel

lemma quarter_33_0 : ∀ j < 4, tile 33 (0+j) = true :=
  four (tile 33) 0 tile_33_0 tile_33_1 tile_33_2 tile_33_3

lemma quarter_33_1 : ∀ j < 4, tile 33 (4+j) = true :=
  four (tile 33) 4 tile_33_4 tile_33_5 tile_33_6 tile_33_7

lemma quarter_33_2 : ∀ j < 4, tile 33 (8+j) = true :=
  four (tile 33) 8 tile_33_8 tile_33_9 tile_33_10 tile_33_11

lemma quarter_33_3 : ∀ j < 4, tile 33 (12+j) = true :=
  four (tile 33) 12 tile_33_12 tile_33_13 tile_33_14 tile_33_15

theorem row_33 : Row 33 :=
  sixteen (tile 33) quarter_33_0 quarter_33_1 quarter_33_2 quarter_33_3

end PachSelection.Orthant.Star
