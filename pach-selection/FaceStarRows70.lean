module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_70_0 : tile 70 0 = true := by decide +kernel
theorem tile_70_1 : tile 70 1 = true := by decide +kernel
theorem tile_70_2 : tile 70 2 = true := by decide +kernel
theorem tile_70_3 : tile 70 3 = true := by decide +kernel
theorem tile_70_4 : tile 70 4 = true := by decide +kernel
theorem tile_70_5 : tile 70 5 = true := by decide +kernel
theorem tile_70_6 : tile 70 6 = true := by decide +kernel
theorem tile_70_7 : tile 70 7 = true := by decide +kernel
theorem tile_70_8 : tile 70 8 = true := by decide +kernel
theorem tile_70_9 : tile 70 9 = true := by decide +kernel
theorem tile_70_10 : tile 70 10 = true := by decide +kernel
theorem tile_70_11 : tile 70 11 = true := by decide +kernel
theorem tile_70_12 : tile 70 12 = true := by decide +kernel
theorem tile_70_13 : tile 70 13 = true := by decide +kernel
theorem tile_70_14 : tile 70 14 = true := by decide +kernel
theorem tile_70_15 : tile 70 15 = true := by decide +kernel

lemma quarter_70_0 : ∀ j < 4, tile 70 (0+j) = true :=
  four (tile 70) 0 tile_70_0 tile_70_1 tile_70_2 tile_70_3

lemma quarter_70_1 : ∀ j < 4, tile 70 (4+j) = true :=
  four (tile 70) 4 tile_70_4 tile_70_5 tile_70_6 tile_70_7

lemma quarter_70_2 : ∀ j < 4, tile 70 (8+j) = true :=
  four (tile 70) 8 tile_70_8 tile_70_9 tile_70_10 tile_70_11

lemma quarter_70_3 : ∀ j < 4, tile 70 (12+j) = true :=
  four (tile 70) 12 tile_70_12 tile_70_13 tile_70_14 tile_70_15

theorem row_70 : Row 70 :=
  sixteen (tile 70) quarter_70_0 quarter_70_1 quarter_70_2 quarter_70_3

theorem tile_71_0 : tile 71 0 = true := by decide +kernel
theorem tile_71_1 : tile 71 1 = true := by decide +kernel
theorem tile_71_2 : tile 71 2 = true := by decide +kernel
theorem tile_71_3 : tile 71 3 = true := by decide +kernel
theorem tile_71_4 : tile 71 4 = true := by decide +kernel
theorem tile_71_5 : tile 71 5 = true := by decide +kernel
theorem tile_71_6 : tile 71 6 = true := by decide +kernel
theorem tile_71_7 : tile 71 7 = true := by decide +kernel
theorem tile_71_8 : tile 71 8 = true := by decide +kernel
theorem tile_71_9 : tile 71 9 = true := by decide +kernel
theorem tile_71_10 : tile 71 10 = true := by decide +kernel
theorem tile_71_11 : tile 71 11 = true := by decide +kernel
theorem tile_71_12 : tile 71 12 = true := by decide +kernel
theorem tile_71_13 : tile 71 13 = true := by decide +kernel
theorem tile_71_14 : tile 71 14 = true := by decide +kernel
theorem tile_71_15 : tile 71 15 = true := by decide +kernel

lemma quarter_71_0 : ∀ j < 4, tile 71 (0+j) = true :=
  four (tile 71) 0 tile_71_0 tile_71_1 tile_71_2 tile_71_3

lemma quarter_71_1 : ∀ j < 4, tile 71 (4+j) = true :=
  four (tile 71) 4 tile_71_4 tile_71_5 tile_71_6 tile_71_7

lemma quarter_71_2 : ∀ j < 4, tile 71 (8+j) = true :=
  four (tile 71) 8 tile_71_8 tile_71_9 tile_71_10 tile_71_11

lemma quarter_71_3 : ∀ j < 4, tile 71 (12+j) = true :=
  four (tile 71) 12 tile_71_12 tile_71_13 tile_71_14 tile_71_15

theorem row_71 : Row 71 :=
  sixteen (tile 71) quarter_71_0 quarter_71_1 quarter_71_2 quarter_71_3

end PachSelection.Orthant.Star
