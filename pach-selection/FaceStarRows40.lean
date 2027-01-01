module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_40_0 : tile 40 0 = true := by decide +kernel
theorem tile_40_1 : tile 40 1 = true := by decide +kernel
theorem tile_40_2 : tile 40 2 = true := by decide +kernel
theorem tile_40_3 : tile 40 3 = true := by decide +kernel
theorem tile_40_4 : tile 40 4 = true := by decide +kernel
theorem tile_40_5 : tile 40 5 = true := by decide +kernel
theorem tile_40_6 : tile 40 6 = true := by decide +kernel
theorem tile_40_7 : tile 40 7 = true := by decide +kernel
theorem tile_40_8 : tile 40 8 = true := by decide +kernel
theorem tile_40_9 : tile 40 9 = true := by decide +kernel
theorem tile_40_10 : tile 40 10 = true := by decide +kernel
theorem tile_40_11 : tile 40 11 = true := by decide +kernel
theorem tile_40_12 : tile 40 12 = true := by decide +kernel
theorem tile_40_13 : tile 40 13 = true := by decide +kernel
theorem tile_40_14 : tile 40 14 = true := by decide +kernel
theorem tile_40_15 : tile 40 15 = true := by decide +kernel

lemma quarter_40_0 : ∀ j < 4, tile 40 (0+j) = true :=
  four (tile 40) 0 tile_40_0 tile_40_1 tile_40_2 tile_40_3

lemma quarter_40_1 : ∀ j < 4, tile 40 (4+j) = true :=
  four (tile 40) 4 tile_40_4 tile_40_5 tile_40_6 tile_40_7

lemma quarter_40_2 : ∀ j < 4, tile 40 (8+j) = true :=
  four (tile 40) 8 tile_40_8 tile_40_9 tile_40_10 tile_40_11

lemma quarter_40_3 : ∀ j < 4, tile 40 (12+j) = true :=
  four (tile 40) 12 tile_40_12 tile_40_13 tile_40_14 tile_40_15

theorem row_40 : Row 40 :=
  sixteen (tile 40) quarter_40_0 quarter_40_1 quarter_40_2 quarter_40_3

theorem tile_41_0 : tile 41 0 = true := by decide +kernel
theorem tile_41_1 : tile 41 1 = true := by decide +kernel
theorem tile_41_2 : tile 41 2 = true := by decide +kernel
theorem tile_41_3 : tile 41 3 = true := by decide +kernel
theorem tile_41_4 : tile 41 4 = true := by decide +kernel
theorem tile_41_5 : tile 41 5 = true := by decide +kernel
theorem tile_41_6 : tile 41 6 = true := by decide +kernel
theorem tile_41_7 : tile 41 7 = true := by decide +kernel
theorem tile_41_8 : tile 41 8 = true := by decide +kernel
theorem tile_41_9 : tile 41 9 = true := by decide +kernel
theorem tile_41_10 : tile 41 10 = true := by decide +kernel
theorem tile_41_11 : tile 41 11 = true := by decide +kernel
theorem tile_41_12 : tile 41 12 = true := by decide +kernel
theorem tile_41_13 : tile 41 13 = true := by decide +kernel
theorem tile_41_14 : tile 41 14 = true := by decide +kernel
theorem tile_41_15 : tile 41 15 = true := by decide +kernel

lemma quarter_41_0 : ∀ j < 4, tile 41 (0+j) = true :=
  four (tile 41) 0 tile_41_0 tile_41_1 tile_41_2 tile_41_3

lemma quarter_41_1 : ∀ j < 4, tile 41 (4+j) = true :=
  four (tile 41) 4 tile_41_4 tile_41_5 tile_41_6 tile_41_7

lemma quarter_41_2 : ∀ j < 4, tile 41 (8+j) = true :=
  four (tile 41) 8 tile_41_8 tile_41_9 tile_41_10 tile_41_11

lemma quarter_41_3 : ∀ j < 4, tile 41 (12+j) = true :=
  four (tile 41) 12 tile_41_12 tile_41_13 tile_41_14 tile_41_15

theorem row_41 : Row 41 :=
  sixteen (tile 41) quarter_41_0 quarter_41_1 quarter_41_2 quarter_41_3

end PachSelection.Orthant.Star
