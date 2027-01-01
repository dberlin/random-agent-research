module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_2_0 : tile 2 0 = true := by decide +kernel
theorem tile_2_1 : tile 2 1 = true := by decide +kernel
theorem tile_2_2 : tile 2 2 = true := by decide +kernel
theorem tile_2_3 : tile 2 3 = true := by decide +kernel
theorem tile_2_4 : tile 2 4 = true := by decide +kernel
theorem tile_2_5 : tile 2 5 = true := by decide +kernel
theorem tile_2_6 : tile 2 6 = true := by decide +kernel
theorem tile_2_7 : tile 2 7 = true := by decide +kernel
theorem tile_2_8 : tile 2 8 = true := by decide +kernel
theorem tile_2_9 : tile 2 9 = true := by decide +kernel
theorem tile_2_10 : tile 2 10 = true := by decide +kernel
theorem tile_2_11 : tile 2 11 = true := by decide +kernel
theorem tile_2_12 : tile 2 12 = true := by decide +kernel
theorem tile_2_13 : tile 2 13 = true := by decide +kernel
theorem tile_2_14 : tile 2 14 = true := by decide +kernel
theorem tile_2_15 : tile 2 15 = true := by decide +kernel

lemma quarter_2_0 : ∀ j < 4, tile 2 (0+j) = true :=
  four (tile 2) 0 tile_2_0 tile_2_1 tile_2_2 tile_2_3

lemma quarter_2_1 : ∀ j < 4, tile 2 (4+j) = true :=
  four (tile 2) 4 tile_2_4 tile_2_5 tile_2_6 tile_2_7

lemma quarter_2_2 : ∀ j < 4, tile 2 (8+j) = true :=
  four (tile 2) 8 tile_2_8 tile_2_9 tile_2_10 tile_2_11

lemma quarter_2_3 : ∀ j < 4, tile 2 (12+j) = true :=
  four (tile 2) 12 tile_2_12 tile_2_13 tile_2_14 tile_2_15

theorem row_2 : Row 2 :=
  sixteen (tile 2) quarter_2_0 quarter_2_1 quarter_2_2 quarter_2_3

theorem tile_3_0 : tile 3 0 = true := by decide +kernel
theorem tile_3_1 : tile 3 1 = true := by decide +kernel
theorem tile_3_2 : tile 3 2 = true := by decide +kernel
theorem tile_3_3 : tile 3 3 = true := by decide +kernel
theorem tile_3_4 : tile 3 4 = true := by decide +kernel
theorem tile_3_5 : tile 3 5 = true := by decide +kernel
theorem tile_3_6 : tile 3 6 = true := by decide +kernel
theorem tile_3_7 : tile 3 7 = true := by decide +kernel
theorem tile_3_8 : tile 3 8 = true := by decide +kernel
theorem tile_3_9 : tile 3 9 = true := by decide +kernel
theorem tile_3_10 : tile 3 10 = true := by decide +kernel
theorem tile_3_11 : tile 3 11 = true := by decide +kernel
theorem tile_3_12 : tile 3 12 = true := by decide +kernel
theorem tile_3_13 : tile 3 13 = true := by decide +kernel
theorem tile_3_14 : tile 3 14 = true := by decide +kernel
theorem tile_3_15 : tile 3 15 = true := by decide +kernel

lemma quarter_3_0 : ∀ j < 4, tile 3 (0+j) = true :=
  four (tile 3) 0 tile_3_0 tile_3_1 tile_3_2 tile_3_3

lemma quarter_3_1 : ∀ j < 4, tile 3 (4+j) = true :=
  four (tile 3) 4 tile_3_4 tile_3_5 tile_3_6 tile_3_7

lemma quarter_3_2 : ∀ j < 4, tile 3 (8+j) = true :=
  four (tile 3) 8 tile_3_8 tile_3_9 tile_3_10 tile_3_11

lemma quarter_3_3 : ∀ j < 4, tile 3 (12+j) = true :=
  four (tile 3) 12 tile_3_12 tile_3_13 tile_3_14 tile_3_15

theorem row_3 : Row 3 :=
  sixteen (tile 3) quarter_3_0 quarter_3_1 quarter_3_2 quarter_3_3

end PachSelection.Orthant.Star
