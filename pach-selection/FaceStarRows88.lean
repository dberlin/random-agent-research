module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_88_0 : tile 88 0 = true := by decide +kernel
theorem tile_88_1 : tile 88 1 = true := by decide +kernel
theorem tile_88_2 : tile 88 2 = true := by decide +kernel
theorem tile_88_3 : tile 88 3 = true := by decide +kernel
theorem tile_88_4 : tile 88 4 = true := by decide +kernel
theorem tile_88_5 : tile 88 5 = true := by decide +kernel
theorem tile_88_6 : tile 88 6 = true := by decide +kernel
theorem tile_88_7 : tile 88 7 = true := by decide +kernel
theorem tile_88_8 : tile 88 8 = true := by decide +kernel
theorem tile_88_9 : tile 88 9 = true := by decide +kernel
theorem tile_88_10 : tile 88 10 = true := by decide +kernel
theorem tile_88_11 : tile 88 11 = true := by decide +kernel
theorem tile_88_12 : tile 88 12 = true := by decide +kernel
theorem tile_88_13 : tile 88 13 = true := by decide +kernel
theorem tile_88_14 : tile 88 14 = true := by decide +kernel
theorem tile_88_15 : tile 88 15 = true := by decide +kernel

lemma quarter_88_0 : ∀ j < 4, tile 88 (0+j) = true :=
  four (tile 88) 0 tile_88_0 tile_88_1 tile_88_2 tile_88_3

lemma quarter_88_1 : ∀ j < 4, tile 88 (4+j) = true :=
  four (tile 88) 4 tile_88_4 tile_88_5 tile_88_6 tile_88_7

lemma quarter_88_2 : ∀ j < 4, tile 88 (8+j) = true :=
  four (tile 88) 8 tile_88_8 tile_88_9 tile_88_10 tile_88_11

lemma quarter_88_3 : ∀ j < 4, tile 88 (12+j) = true :=
  four (tile 88) 12 tile_88_12 tile_88_13 tile_88_14 tile_88_15

theorem row_88 : Row 88 :=
  sixteen (tile 88) quarter_88_0 quarter_88_1 quarter_88_2 quarter_88_3

theorem tile_89_0 : tile 89 0 = true := by decide +kernel
theorem tile_89_1 : tile 89 1 = true := by decide +kernel
theorem tile_89_2 : tile 89 2 = true := by decide +kernel
theorem tile_89_3 : tile 89 3 = true := by decide +kernel
theorem tile_89_4 : tile 89 4 = true := by decide +kernel
theorem tile_89_5 : tile 89 5 = true := by decide +kernel
theorem tile_89_6 : tile 89 6 = true := by decide +kernel
theorem tile_89_7 : tile 89 7 = true := by decide +kernel
theorem tile_89_8 : tile 89 8 = true := by decide +kernel
theorem tile_89_9 : tile 89 9 = true := by decide +kernel
theorem tile_89_10 : tile 89 10 = true := by decide +kernel
theorem tile_89_11 : tile 89 11 = true := by decide +kernel
theorem tile_89_12 : tile 89 12 = true := by decide +kernel
theorem tile_89_13 : tile 89 13 = true := by decide +kernel
theorem tile_89_14 : tile 89 14 = true := by decide +kernel
theorem tile_89_15 : tile 89 15 = true := by decide +kernel

lemma quarter_89_0 : ∀ j < 4, tile 89 (0+j) = true :=
  four (tile 89) 0 tile_89_0 tile_89_1 tile_89_2 tile_89_3

lemma quarter_89_1 : ∀ j < 4, tile 89 (4+j) = true :=
  four (tile 89) 4 tile_89_4 tile_89_5 tile_89_6 tile_89_7

lemma quarter_89_2 : ∀ j < 4, tile 89 (8+j) = true :=
  four (tile 89) 8 tile_89_8 tile_89_9 tile_89_10 tile_89_11

lemma quarter_89_3 : ∀ j < 4, tile 89 (12+j) = true :=
  four (tile 89) 12 tile_89_12 tile_89_13 tile_89_14 tile_89_15

theorem row_89 : Row 89 :=
  sixteen (tile 89) quarter_89_0 quarter_89_1 quarter_89_2 quarter_89_3

end PachSelection.Orthant.Star
