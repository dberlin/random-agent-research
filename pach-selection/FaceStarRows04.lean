module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_4_0 : tile 4 0 = true := by decide +kernel
theorem tile_4_1 : tile 4 1 = true := by decide +kernel
theorem tile_4_2 : tile 4 2 = true := by decide +kernel
theorem tile_4_3 : tile 4 3 = true := by decide +kernel
theorem tile_4_4 : tile 4 4 = true := by decide +kernel
theorem tile_4_5 : tile 4 5 = true := by decide +kernel
theorem tile_4_6 : tile 4 6 = true := by decide +kernel
theorem tile_4_7 : tile 4 7 = true := by decide +kernel
theorem tile_4_8 : tile 4 8 = true := by decide +kernel
theorem tile_4_9 : tile 4 9 = true := by decide +kernel
theorem tile_4_10 : tile 4 10 = true := by decide +kernel
theorem tile_4_11 : tile 4 11 = true := by decide +kernel
theorem tile_4_12 : tile 4 12 = true := by decide +kernel
theorem tile_4_13 : tile 4 13 = true := by decide +kernel
theorem tile_4_14 : tile 4 14 = true := by decide +kernel
theorem tile_4_15 : tile 4 15 = true := by decide +kernel

lemma quarter_4_0 : ∀ j < 4, tile 4 (0+j) = true :=
  four (tile 4) 0 tile_4_0 tile_4_1 tile_4_2 tile_4_3

lemma quarter_4_1 : ∀ j < 4, tile 4 (4+j) = true :=
  four (tile 4) 4 tile_4_4 tile_4_5 tile_4_6 tile_4_7

lemma quarter_4_2 : ∀ j < 4, tile 4 (8+j) = true :=
  four (tile 4) 8 tile_4_8 tile_4_9 tile_4_10 tile_4_11

lemma quarter_4_3 : ∀ j < 4, tile 4 (12+j) = true :=
  four (tile 4) 12 tile_4_12 tile_4_13 tile_4_14 tile_4_15

theorem row_4 : Row 4 :=
  sixteen (tile 4) quarter_4_0 quarter_4_1 quarter_4_2 quarter_4_3

theorem tile_5_0 : tile 5 0 = true := by decide +kernel
theorem tile_5_1 : tile 5 1 = true := by decide +kernel
theorem tile_5_2 : tile 5 2 = true := by decide +kernel
theorem tile_5_3 : tile 5 3 = true := by decide +kernel
theorem tile_5_4 : tile 5 4 = true := by decide +kernel
theorem tile_5_5 : tile 5 5 = true := by decide +kernel
theorem tile_5_6 : tile 5 6 = true := by decide +kernel
theorem tile_5_7 : tile 5 7 = true := by decide +kernel
theorem tile_5_8 : tile 5 8 = true := by decide +kernel
theorem tile_5_9 : tile 5 9 = true := by decide +kernel
theorem tile_5_10 : tile 5 10 = true := by decide +kernel
theorem tile_5_11 : tile 5 11 = true := by decide +kernel
theorem tile_5_12 : tile 5 12 = true := by decide +kernel
theorem tile_5_13 : tile 5 13 = true := by decide +kernel
theorem tile_5_14 : tile 5 14 = true := by decide +kernel
theorem tile_5_15 : tile 5 15 = true := by decide +kernel

lemma quarter_5_0 : ∀ j < 4, tile 5 (0+j) = true :=
  four (tile 5) 0 tile_5_0 tile_5_1 tile_5_2 tile_5_3

lemma quarter_5_1 : ∀ j < 4, tile 5 (4+j) = true :=
  four (tile 5) 4 tile_5_4 tile_5_5 tile_5_6 tile_5_7

lemma quarter_5_2 : ∀ j < 4, tile 5 (8+j) = true :=
  four (tile 5) 8 tile_5_8 tile_5_9 tile_5_10 tile_5_11

lemma quarter_5_3 : ∀ j < 4, tile 5 (12+j) = true :=
  four (tile 5) 12 tile_5_12 tile_5_13 tile_5_14 tile_5_15

theorem row_5 : Row 5 :=
  sixteen (tile 5) quarter_5_0 quarter_5_1 quarter_5_2 quarter_5_3

end PachSelection.Orthant.Star
