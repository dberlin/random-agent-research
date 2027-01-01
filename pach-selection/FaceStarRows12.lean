module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_12_0 : tile 12 0 = true := by decide +kernel
theorem tile_12_1 : tile 12 1 = true := by decide +kernel
theorem tile_12_2 : tile 12 2 = true := by decide +kernel
theorem tile_12_3 : tile 12 3 = true := by decide +kernel
theorem tile_12_4 : tile 12 4 = true := by decide +kernel
theorem tile_12_5 : tile 12 5 = true := by decide +kernel
theorem tile_12_6 : tile 12 6 = true := by decide +kernel
theorem tile_12_7 : tile 12 7 = true := by decide +kernel
theorem tile_12_8 : tile 12 8 = true := by decide +kernel
theorem tile_12_9 : tile 12 9 = true := by decide +kernel
theorem tile_12_10 : tile 12 10 = true := by decide +kernel
theorem tile_12_11 : tile 12 11 = true := by decide +kernel
theorem tile_12_12 : tile 12 12 = true := by decide +kernel
theorem tile_12_13 : tile 12 13 = true := by decide +kernel
theorem tile_12_14 : tile 12 14 = true := by decide +kernel
theorem tile_12_15 : tile 12 15 = true := by decide +kernel

lemma quarter_12_0 : ∀ j < 4, tile 12 (0+j) = true :=
  four (tile 12) 0 tile_12_0 tile_12_1 tile_12_2 tile_12_3

lemma quarter_12_1 : ∀ j < 4, tile 12 (4+j) = true :=
  four (tile 12) 4 tile_12_4 tile_12_5 tile_12_6 tile_12_7

lemma quarter_12_2 : ∀ j < 4, tile 12 (8+j) = true :=
  four (tile 12) 8 tile_12_8 tile_12_9 tile_12_10 tile_12_11

lemma quarter_12_3 : ∀ j < 4, tile 12 (12+j) = true :=
  four (tile 12) 12 tile_12_12 tile_12_13 tile_12_14 tile_12_15

theorem row_12 : Row 12 :=
  sixteen (tile 12) quarter_12_0 quarter_12_1 quarter_12_2 quarter_12_3

theorem tile_13_0 : tile 13 0 = true := by decide +kernel
theorem tile_13_1 : tile 13 1 = true := by decide +kernel
theorem tile_13_2 : tile 13 2 = true := by decide +kernel
theorem tile_13_3 : tile 13 3 = true := by decide +kernel
theorem tile_13_4 : tile 13 4 = true := by decide +kernel
theorem tile_13_5 : tile 13 5 = true := by decide +kernel
theorem tile_13_6 : tile 13 6 = true := by decide +kernel
theorem tile_13_7 : tile 13 7 = true := by decide +kernel
theorem tile_13_8 : tile 13 8 = true := by decide +kernel
theorem tile_13_9 : tile 13 9 = true := by decide +kernel
theorem tile_13_10 : tile 13 10 = true := by decide +kernel
theorem tile_13_11 : tile 13 11 = true := by decide +kernel
theorem tile_13_12 : tile 13 12 = true := by decide +kernel
theorem tile_13_13 : tile 13 13 = true := by decide +kernel
theorem tile_13_14 : tile 13 14 = true := by decide +kernel
theorem tile_13_15 : tile 13 15 = true := by decide +kernel

lemma quarter_13_0 : ∀ j < 4, tile 13 (0+j) = true :=
  four (tile 13) 0 tile_13_0 tile_13_1 tile_13_2 tile_13_3

lemma quarter_13_1 : ∀ j < 4, tile 13 (4+j) = true :=
  four (tile 13) 4 tile_13_4 tile_13_5 tile_13_6 tile_13_7

lemma quarter_13_2 : ∀ j < 4, tile 13 (8+j) = true :=
  four (tile 13) 8 tile_13_8 tile_13_9 tile_13_10 tile_13_11

lemma quarter_13_3 : ∀ j < 4, tile 13 (12+j) = true :=
  four (tile 13) 12 tile_13_12 tile_13_13 tile_13_14 tile_13_15

theorem row_13 : Row 13 :=
  sixteen (tile 13) quarter_13_0 quarter_13_1 quarter_13_2 quarter_13_3

end PachSelection.Orthant.Star
