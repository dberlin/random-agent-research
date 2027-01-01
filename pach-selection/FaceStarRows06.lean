module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_6_0 : tile 6 0 = true := by decide +kernel
theorem tile_6_1 : tile 6 1 = true := by decide +kernel
theorem tile_6_2 : tile 6 2 = true := by decide +kernel
theorem tile_6_3 : tile 6 3 = true := by decide +kernel
theorem tile_6_4 : tile 6 4 = true := by decide +kernel
theorem tile_6_5 : tile 6 5 = true := by decide +kernel
theorem tile_6_6 : tile 6 6 = true := by decide +kernel
theorem tile_6_7 : tile 6 7 = true := by decide +kernel
theorem tile_6_8 : tile 6 8 = true := by decide +kernel
theorem tile_6_9 : tile 6 9 = true := by decide +kernel
theorem tile_6_10 : tile 6 10 = true := by decide +kernel
theorem tile_6_11 : tile 6 11 = true := by decide +kernel
theorem tile_6_12 : tile 6 12 = true := by decide +kernel
theorem tile_6_13 : tile 6 13 = true := by decide +kernel
theorem tile_6_14 : tile 6 14 = true := by decide +kernel
theorem tile_6_15 : tile 6 15 = true := by decide +kernel

lemma quarter_6_0 : ∀ j < 4, tile 6 (0+j) = true :=
  four (tile 6) 0 tile_6_0 tile_6_1 tile_6_2 tile_6_3

lemma quarter_6_1 : ∀ j < 4, tile 6 (4+j) = true :=
  four (tile 6) 4 tile_6_4 tile_6_5 tile_6_6 tile_6_7

lemma quarter_6_2 : ∀ j < 4, tile 6 (8+j) = true :=
  four (tile 6) 8 tile_6_8 tile_6_9 tile_6_10 tile_6_11

lemma quarter_6_3 : ∀ j < 4, tile 6 (12+j) = true :=
  four (tile 6) 12 tile_6_12 tile_6_13 tile_6_14 tile_6_15

theorem row_6 : Row 6 :=
  sixteen (tile 6) quarter_6_0 quarter_6_1 quarter_6_2 quarter_6_3

theorem tile_7_0 : tile 7 0 = true := by decide +kernel
theorem tile_7_1 : tile 7 1 = true := by decide +kernel
theorem tile_7_2 : tile 7 2 = true := by decide +kernel
theorem tile_7_3 : tile 7 3 = true := by decide +kernel
theorem tile_7_4 : tile 7 4 = true := by decide +kernel
theorem tile_7_5 : tile 7 5 = true := by decide +kernel
theorem tile_7_6 : tile 7 6 = true := by decide +kernel
theorem tile_7_7 : tile 7 7 = true := by decide +kernel
theorem tile_7_8 : tile 7 8 = true := by decide +kernel
theorem tile_7_9 : tile 7 9 = true := by decide +kernel
theorem tile_7_10 : tile 7 10 = true := by decide +kernel
theorem tile_7_11 : tile 7 11 = true := by decide +kernel
theorem tile_7_12 : tile 7 12 = true := by decide +kernel
theorem tile_7_13 : tile 7 13 = true := by decide +kernel
theorem tile_7_14 : tile 7 14 = true := by decide +kernel
theorem tile_7_15 : tile 7 15 = true := by decide +kernel

lemma quarter_7_0 : ∀ j < 4, tile 7 (0+j) = true :=
  four (tile 7) 0 tile_7_0 tile_7_1 tile_7_2 tile_7_3

lemma quarter_7_1 : ∀ j < 4, tile 7 (4+j) = true :=
  four (tile 7) 4 tile_7_4 tile_7_5 tile_7_6 tile_7_7

lemma quarter_7_2 : ∀ j < 4, tile 7 (8+j) = true :=
  four (tile 7) 8 tile_7_8 tile_7_9 tile_7_10 tile_7_11

lemma quarter_7_3 : ∀ j < 4, tile 7 (12+j) = true :=
  four (tile 7) 12 tile_7_12 tile_7_13 tile_7_14 tile_7_15

theorem row_7 : Row 7 :=
  sixteen (tile 7) quarter_7_0 quarter_7_1 quarter_7_2 quarter_7_3

end PachSelection.Orthant.Star
