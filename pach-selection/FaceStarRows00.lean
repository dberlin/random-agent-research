module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_0_0 : tile 0 0 = true := by decide +kernel
theorem tile_0_1 : tile 0 1 = true := by decide +kernel
theorem tile_0_2 : tile 0 2 = true := by decide +kernel
theorem tile_0_3 : tile 0 3 = true := by decide +kernel
theorem tile_0_4 : tile 0 4 = true := by decide +kernel
theorem tile_0_5 : tile 0 5 = true := by decide +kernel
theorem tile_0_6 : tile 0 6 = true := by decide +kernel
theorem tile_0_7 : tile 0 7 = true := by decide +kernel
theorem tile_0_8 : tile 0 8 = true := by decide +kernel
theorem tile_0_9 : tile 0 9 = true := by decide +kernel
theorem tile_0_10 : tile 0 10 = true := by decide +kernel
theorem tile_0_11 : tile 0 11 = true := by decide +kernel
theorem tile_0_12 : tile 0 12 = true := by decide +kernel
theorem tile_0_13 : tile 0 13 = true := by decide +kernel
theorem tile_0_14 : tile 0 14 = true := by decide +kernel
theorem tile_0_15 : tile 0 15 = true := by decide +kernel

lemma quarter_0_0 : ∀ j < 4, tile 0 (0+j) = true :=
  four (tile 0) 0 tile_0_0 tile_0_1 tile_0_2 tile_0_3

lemma quarter_0_1 : ∀ j < 4, tile 0 (4+j) = true :=
  four (tile 0) 4 tile_0_4 tile_0_5 tile_0_6 tile_0_7

lemma quarter_0_2 : ∀ j < 4, tile 0 (8+j) = true :=
  four (tile 0) 8 tile_0_8 tile_0_9 tile_0_10 tile_0_11

lemma quarter_0_3 : ∀ j < 4, tile 0 (12+j) = true :=
  four (tile 0) 12 tile_0_12 tile_0_13 tile_0_14 tile_0_15

theorem row_0 : Row 0 :=
  sixteen (tile 0) quarter_0_0 quarter_0_1 quarter_0_2 quarter_0_3

theorem tile_1_0 : tile 1 0 = true := by decide +kernel
theorem tile_1_1 : tile 1 1 = true := by decide +kernel
theorem tile_1_2 : tile 1 2 = true := by decide +kernel
theorem tile_1_3 : tile 1 3 = true := by decide +kernel
theorem tile_1_4 : tile 1 4 = true := by decide +kernel
theorem tile_1_5 : tile 1 5 = true := by decide +kernel
theorem tile_1_6 : tile 1 6 = true := by decide +kernel
theorem tile_1_7 : tile 1 7 = true := by decide +kernel
theorem tile_1_8 : tile 1 8 = true := by decide +kernel
theorem tile_1_9 : tile 1 9 = true := by decide +kernel
theorem tile_1_10 : tile 1 10 = true := by decide +kernel
theorem tile_1_11 : tile 1 11 = true := by decide +kernel
theorem tile_1_12 : tile 1 12 = true := by decide +kernel
theorem tile_1_13 : tile 1 13 = true := by decide +kernel
theorem tile_1_14 : tile 1 14 = true := by decide +kernel
theorem tile_1_15 : tile 1 15 = true := by decide +kernel

lemma quarter_1_0 : ∀ j < 4, tile 1 (0+j) = true :=
  four (tile 1) 0 tile_1_0 tile_1_1 tile_1_2 tile_1_3

lemma quarter_1_1 : ∀ j < 4, tile 1 (4+j) = true :=
  four (tile 1) 4 tile_1_4 tile_1_5 tile_1_6 tile_1_7

lemma quarter_1_2 : ∀ j < 4, tile 1 (8+j) = true :=
  four (tile 1) 8 tile_1_8 tile_1_9 tile_1_10 tile_1_11

lemma quarter_1_3 : ∀ j < 4, tile 1 (12+j) = true :=
  four (tile 1) 12 tile_1_12 tile_1_13 tile_1_14 tile_1_15

theorem row_1 : Row 1 :=
  sixteen (tile 1) quarter_1_0 quarter_1_1 quarter_1_2 quarter_1_3

end PachSelection.Orthant.Star
