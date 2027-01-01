module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_74_0 : tile 74 0 = true := by decide +kernel
theorem tile_74_1 : tile 74 1 = true := by decide +kernel
theorem tile_74_2 : tile 74 2 = true := by decide +kernel
theorem tile_74_3 : tile 74 3 = true := by decide +kernel
theorem tile_74_4 : tile 74 4 = true := by decide +kernel
theorem tile_74_5 : tile 74 5 = true := by decide +kernel
theorem tile_74_6 : tile 74 6 = true := by decide +kernel
theorem tile_74_7 : tile 74 7 = true := by decide +kernel
theorem tile_74_8 : tile 74 8 = true := by decide +kernel
theorem tile_74_9 : tile 74 9 = true := by decide +kernel
theorem tile_74_10 : tile 74 10 = true := by decide +kernel
theorem tile_74_11 : tile 74 11 = true := by decide +kernel
theorem tile_74_12 : tile 74 12 = true := by decide +kernel
theorem tile_74_13 : tile 74 13 = true := by decide +kernel
theorem tile_74_14 : tile 74 14 = true := by decide +kernel
theorem tile_74_15 : tile 74 15 = true := by decide +kernel

lemma quarter_74_0 : ∀ j < 4, tile 74 (0+j) = true :=
  four (tile 74) 0 tile_74_0 tile_74_1 tile_74_2 tile_74_3

lemma quarter_74_1 : ∀ j < 4, tile 74 (4+j) = true :=
  four (tile 74) 4 tile_74_4 tile_74_5 tile_74_6 tile_74_7

lemma quarter_74_2 : ∀ j < 4, tile 74 (8+j) = true :=
  four (tile 74) 8 tile_74_8 tile_74_9 tile_74_10 tile_74_11

lemma quarter_74_3 : ∀ j < 4, tile 74 (12+j) = true :=
  four (tile 74) 12 tile_74_12 tile_74_13 tile_74_14 tile_74_15

theorem row_74 : Row 74 :=
  sixteen (tile 74) quarter_74_0 quarter_74_1 quarter_74_2 quarter_74_3

theorem tile_75_0 : tile 75 0 = true := by decide +kernel
theorem tile_75_1 : tile 75 1 = true := by decide +kernel
theorem tile_75_2 : tile 75 2 = true := by decide +kernel
theorem tile_75_3 : tile 75 3 = true := by decide +kernel
theorem tile_75_4 : tile 75 4 = true := by decide +kernel
theorem tile_75_5 : tile 75 5 = true := by decide +kernel
theorem tile_75_6 : tile 75 6 = true := by decide +kernel
theorem tile_75_7 : tile 75 7 = true := by decide +kernel
theorem tile_75_8 : tile 75 8 = true := by decide +kernel
theorem tile_75_9 : tile 75 9 = true := by decide +kernel
theorem tile_75_10 : tile 75 10 = true := by decide +kernel
theorem tile_75_11 : tile 75 11 = true := by decide +kernel
theorem tile_75_12 : tile 75 12 = true := by decide +kernel
theorem tile_75_13 : tile 75 13 = true := by decide +kernel
theorem tile_75_14 : tile 75 14 = true := by decide +kernel
theorem tile_75_15 : tile 75 15 = true := by decide +kernel

lemma quarter_75_0 : ∀ j < 4, tile 75 (0+j) = true :=
  four (tile 75) 0 tile_75_0 tile_75_1 tile_75_2 tile_75_3

lemma quarter_75_1 : ∀ j < 4, tile 75 (4+j) = true :=
  four (tile 75) 4 tile_75_4 tile_75_5 tile_75_6 tile_75_7

lemma quarter_75_2 : ∀ j < 4, tile 75 (8+j) = true :=
  four (tile 75) 8 tile_75_8 tile_75_9 tile_75_10 tile_75_11

lemma quarter_75_3 : ∀ j < 4, tile 75 (12+j) = true :=
  four (tile 75) 12 tile_75_12 tile_75_13 tile_75_14 tile_75_15

theorem row_75 : Row 75 :=
  sixteen (tile 75) quarter_75_0 quarter_75_1 quarter_75_2 quarter_75_3

end PachSelection.Orthant.Star
