module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_78_0 : tile 78 0 = true := by decide +kernel
theorem tile_78_1 : tile 78 1 = true := by decide +kernel
theorem tile_78_2 : tile 78 2 = true := by decide +kernel
theorem tile_78_3 : tile 78 3 = true := by decide +kernel
theorem tile_78_4 : tile 78 4 = true := by decide +kernel
theorem tile_78_5 : tile 78 5 = true := by decide +kernel
theorem tile_78_6 : tile 78 6 = true := by decide +kernel
theorem tile_78_7 : tile 78 7 = true := by decide +kernel
theorem tile_78_8 : tile 78 8 = true := by decide +kernel
theorem tile_78_9 : tile 78 9 = true := by decide +kernel
theorem tile_78_10 : tile 78 10 = true := by decide +kernel
theorem tile_78_11 : tile 78 11 = true := by decide +kernel
theorem tile_78_12 : tile 78 12 = true := by decide +kernel
theorem tile_78_13 : tile 78 13 = true := by decide +kernel
theorem tile_78_14 : tile 78 14 = true := by decide +kernel
theorem tile_78_15 : tile 78 15 = true := by decide +kernel

lemma quarter_78_0 : ∀ j < 4, tile 78 (0+j) = true :=
  four (tile 78) 0 tile_78_0 tile_78_1 tile_78_2 tile_78_3

lemma quarter_78_1 : ∀ j < 4, tile 78 (4+j) = true :=
  four (tile 78) 4 tile_78_4 tile_78_5 tile_78_6 tile_78_7

lemma quarter_78_2 : ∀ j < 4, tile 78 (8+j) = true :=
  four (tile 78) 8 tile_78_8 tile_78_9 tile_78_10 tile_78_11

lemma quarter_78_3 : ∀ j < 4, tile 78 (12+j) = true :=
  four (tile 78) 12 tile_78_12 tile_78_13 tile_78_14 tile_78_15

theorem row_78 : Row 78 :=
  sixteen (tile 78) quarter_78_0 quarter_78_1 quarter_78_2 quarter_78_3

theorem tile_79_0 : tile 79 0 = true := by decide +kernel
theorem tile_79_1 : tile 79 1 = true := by decide +kernel
theorem tile_79_2 : tile 79 2 = true := by decide +kernel
theorem tile_79_3 : tile 79 3 = true := by decide +kernel
theorem tile_79_4 : tile 79 4 = true := by decide +kernel
theorem tile_79_5 : tile 79 5 = true := by decide +kernel
theorem tile_79_6 : tile 79 6 = true := by decide +kernel
theorem tile_79_7 : tile 79 7 = true := by decide +kernel
theorem tile_79_8 : tile 79 8 = true := by decide +kernel
theorem tile_79_9 : tile 79 9 = true := by decide +kernel
theorem tile_79_10 : tile 79 10 = true := by decide +kernel
theorem tile_79_11 : tile 79 11 = true := by decide +kernel
theorem tile_79_12 : tile 79 12 = true := by decide +kernel
theorem tile_79_13 : tile 79 13 = true := by decide +kernel
theorem tile_79_14 : tile 79 14 = true := by decide +kernel
theorem tile_79_15 : tile 79 15 = true := by decide +kernel

lemma quarter_79_0 : ∀ j < 4, tile 79 (0+j) = true :=
  four (tile 79) 0 tile_79_0 tile_79_1 tile_79_2 tile_79_3

lemma quarter_79_1 : ∀ j < 4, tile 79 (4+j) = true :=
  four (tile 79) 4 tile_79_4 tile_79_5 tile_79_6 tile_79_7

lemma quarter_79_2 : ∀ j < 4, tile 79 (8+j) = true :=
  four (tile 79) 8 tile_79_8 tile_79_9 tile_79_10 tile_79_11

lemma quarter_79_3 : ∀ j < 4, tile 79 (12+j) = true :=
  four (tile 79) 12 tile_79_12 tile_79_13 tile_79_14 tile_79_15

theorem row_79 : Row 79 :=
  sixteen (tile 79) quarter_79_0 quarter_79_1 quarter_79_2 quarter_79_3

end PachSelection.Orthant.Star
