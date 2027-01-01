module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_28_0 : tile 28 0 = true := by decide +kernel
theorem tile_28_1 : tile 28 1 = true := by decide +kernel
theorem tile_28_2 : tile 28 2 = true := by decide +kernel
theorem tile_28_3 : tile 28 3 = true := by decide +kernel
theorem tile_28_4 : tile 28 4 = true := by decide +kernel
theorem tile_28_5 : tile 28 5 = true := by decide +kernel
theorem tile_28_6 : tile 28 6 = true := by decide +kernel
theorem tile_28_7 : tile 28 7 = true := by decide +kernel
theorem tile_28_8 : tile 28 8 = true := by decide +kernel
theorem tile_28_9 : tile 28 9 = true := by decide +kernel
theorem tile_28_10 : tile 28 10 = true := by decide +kernel
theorem tile_28_11 : tile 28 11 = true := by decide +kernel
theorem tile_28_12 : tile 28 12 = true := by decide +kernel
theorem tile_28_13 : tile 28 13 = true := by decide +kernel
theorem tile_28_14 : tile 28 14 = true := by decide +kernel
theorem tile_28_15 : tile 28 15 = true := by decide +kernel

lemma quarter_28_0 : ∀ j < 4, tile 28 (0+j) = true :=
  four (tile 28) 0 tile_28_0 tile_28_1 tile_28_2 tile_28_3

lemma quarter_28_1 : ∀ j < 4, tile 28 (4+j) = true :=
  four (tile 28) 4 tile_28_4 tile_28_5 tile_28_6 tile_28_7

lemma quarter_28_2 : ∀ j < 4, tile 28 (8+j) = true :=
  four (tile 28) 8 tile_28_8 tile_28_9 tile_28_10 tile_28_11

lemma quarter_28_3 : ∀ j < 4, tile 28 (12+j) = true :=
  four (tile 28) 12 tile_28_12 tile_28_13 tile_28_14 tile_28_15

theorem row_28 : Row 28 :=
  sixteen (tile 28) quarter_28_0 quarter_28_1 quarter_28_2 quarter_28_3

theorem tile_29_0 : tile 29 0 = true := by decide +kernel
theorem tile_29_1 : tile 29 1 = true := by decide +kernel
theorem tile_29_2 : tile 29 2 = true := by decide +kernel
theorem tile_29_3 : tile 29 3 = true := by decide +kernel
theorem tile_29_4 : tile 29 4 = true := by decide +kernel
theorem tile_29_5 : tile 29 5 = true := by decide +kernel
theorem tile_29_6 : tile 29 6 = true := by decide +kernel
theorem tile_29_7 : tile 29 7 = true := by decide +kernel
theorem tile_29_8 : tile 29 8 = true := by decide +kernel
theorem tile_29_9 : tile 29 9 = true := by decide +kernel
theorem tile_29_10 : tile 29 10 = true := by decide +kernel
theorem tile_29_11 : tile 29 11 = true := by decide +kernel
theorem tile_29_12 : tile 29 12 = true := by decide +kernel
theorem tile_29_13 : tile 29 13 = true := by decide +kernel
theorem tile_29_14 : tile 29 14 = true := by decide +kernel
theorem tile_29_15 : tile 29 15 = true := by decide +kernel

lemma quarter_29_0 : ∀ j < 4, tile 29 (0+j) = true :=
  four (tile 29) 0 tile_29_0 tile_29_1 tile_29_2 tile_29_3

lemma quarter_29_1 : ∀ j < 4, tile 29 (4+j) = true :=
  four (tile 29) 4 tile_29_4 tile_29_5 tile_29_6 tile_29_7

lemma quarter_29_2 : ∀ j < 4, tile 29 (8+j) = true :=
  four (tile 29) 8 tile_29_8 tile_29_9 tile_29_10 tile_29_11

lemma quarter_29_3 : ∀ j < 4, tile 29 (12+j) = true :=
  four (tile 29) 12 tile_29_12 tile_29_13 tile_29_14 tile_29_15

theorem row_29 : Row 29 :=
  sixteen (tile 29) quarter_29_0 quarter_29_1 quarter_29_2 quarter_29_3

end PachSelection.Orthant.Star
