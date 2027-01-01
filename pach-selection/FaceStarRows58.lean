module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_58_0 : tile 58 0 = true := by decide +kernel
theorem tile_58_1 : tile 58 1 = true := by decide +kernel
theorem tile_58_2 : tile 58 2 = true := by decide +kernel
theorem tile_58_3 : tile 58 3 = true := by decide +kernel
theorem tile_58_4 : tile 58 4 = true := by decide +kernel
theorem tile_58_5 : tile 58 5 = true := by decide +kernel
theorem tile_58_6 : tile 58 6 = true := by decide +kernel
theorem tile_58_7 : tile 58 7 = true := by decide +kernel
theorem tile_58_8 : tile 58 8 = true := by decide +kernel
theorem tile_58_9 : tile 58 9 = true := by decide +kernel
theorem tile_58_10 : tile 58 10 = true := by decide +kernel
theorem tile_58_11 : tile 58 11 = true := by decide +kernel
theorem tile_58_12 : tile 58 12 = true := by decide +kernel
theorem tile_58_13 : tile 58 13 = true := by decide +kernel
theorem tile_58_14 : tile 58 14 = true := by decide +kernel
theorem tile_58_15 : tile 58 15 = true := by decide +kernel

lemma quarter_58_0 : ∀ j < 4, tile 58 (0+j) = true :=
  four (tile 58) 0 tile_58_0 tile_58_1 tile_58_2 tile_58_3

lemma quarter_58_1 : ∀ j < 4, tile 58 (4+j) = true :=
  four (tile 58) 4 tile_58_4 tile_58_5 tile_58_6 tile_58_7

lemma quarter_58_2 : ∀ j < 4, tile 58 (8+j) = true :=
  four (tile 58) 8 tile_58_8 tile_58_9 tile_58_10 tile_58_11

lemma quarter_58_3 : ∀ j < 4, tile 58 (12+j) = true :=
  four (tile 58) 12 tile_58_12 tile_58_13 tile_58_14 tile_58_15

theorem row_58 : Row 58 :=
  sixteen (tile 58) quarter_58_0 quarter_58_1 quarter_58_2 quarter_58_3

theorem tile_59_0 : tile 59 0 = true := by decide +kernel
theorem tile_59_1 : tile 59 1 = true := by decide +kernel
theorem tile_59_2 : tile 59 2 = true := by decide +kernel
theorem tile_59_3 : tile 59 3 = true := by decide +kernel
theorem tile_59_4 : tile 59 4 = true := by decide +kernel
theorem tile_59_5 : tile 59 5 = true := by decide +kernel
theorem tile_59_6 : tile 59 6 = true := by decide +kernel
theorem tile_59_7 : tile 59 7 = true := by decide +kernel
theorem tile_59_8 : tile 59 8 = true := by decide +kernel
theorem tile_59_9 : tile 59 9 = true := by decide +kernel
theorem tile_59_10 : tile 59 10 = true := by decide +kernel
theorem tile_59_11 : tile 59 11 = true := by decide +kernel
theorem tile_59_12 : tile 59 12 = true := by decide +kernel
theorem tile_59_13 : tile 59 13 = true := by decide +kernel
theorem tile_59_14 : tile 59 14 = true := by decide +kernel
theorem tile_59_15 : tile 59 15 = true := by decide +kernel

lemma quarter_59_0 : ∀ j < 4, tile 59 (0+j) = true :=
  four (tile 59) 0 tile_59_0 tile_59_1 tile_59_2 tile_59_3

lemma quarter_59_1 : ∀ j < 4, tile 59 (4+j) = true :=
  four (tile 59) 4 tile_59_4 tile_59_5 tile_59_6 tile_59_7

lemma quarter_59_2 : ∀ j < 4, tile 59 (8+j) = true :=
  four (tile 59) 8 tile_59_8 tile_59_9 tile_59_10 tile_59_11

lemma quarter_59_3 : ∀ j < 4, tile 59 (12+j) = true :=
  four (tile 59) 12 tile_59_12 tile_59_13 tile_59_14 tile_59_15

theorem row_59 : Row 59 :=
  sixteen (tile 59) quarter_59_0 quarter_59_1 quarter_59_2 quarter_59_3

end PachSelection.Orthant.Star
