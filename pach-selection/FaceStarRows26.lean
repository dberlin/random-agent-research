module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_26_0 : tile 26 0 = true := by decide +kernel
theorem tile_26_1 : tile 26 1 = true := by decide +kernel
theorem tile_26_2 : tile 26 2 = true := by decide +kernel
theorem tile_26_3 : tile 26 3 = true := by decide +kernel
theorem tile_26_4 : tile 26 4 = true := by decide +kernel
theorem tile_26_5 : tile 26 5 = true := by decide +kernel
theorem tile_26_6 : tile 26 6 = true := by decide +kernel
theorem tile_26_7 : tile 26 7 = true := by decide +kernel
theorem tile_26_8 : tile 26 8 = true := by decide +kernel
theorem tile_26_9 : tile 26 9 = true := by decide +kernel
theorem tile_26_10 : tile 26 10 = true := by decide +kernel
theorem tile_26_11 : tile 26 11 = true := by decide +kernel
theorem tile_26_12 : tile 26 12 = true := by decide +kernel
theorem tile_26_13 : tile 26 13 = true := by decide +kernel
theorem tile_26_14 : tile 26 14 = true := by decide +kernel
theorem tile_26_15 : tile 26 15 = true := by decide +kernel

lemma quarter_26_0 : ∀ j < 4, tile 26 (0+j) = true :=
  four (tile 26) 0 tile_26_0 tile_26_1 tile_26_2 tile_26_3

lemma quarter_26_1 : ∀ j < 4, tile 26 (4+j) = true :=
  four (tile 26) 4 tile_26_4 tile_26_5 tile_26_6 tile_26_7

lemma quarter_26_2 : ∀ j < 4, tile 26 (8+j) = true :=
  four (tile 26) 8 tile_26_8 tile_26_9 tile_26_10 tile_26_11

lemma quarter_26_3 : ∀ j < 4, tile 26 (12+j) = true :=
  four (tile 26) 12 tile_26_12 tile_26_13 tile_26_14 tile_26_15

theorem row_26 : Row 26 :=
  sixteen (tile 26) quarter_26_0 quarter_26_1 quarter_26_2 quarter_26_3

theorem tile_27_0 : tile 27 0 = true := by decide +kernel
theorem tile_27_1 : tile 27 1 = true := by decide +kernel
theorem tile_27_2 : tile 27 2 = true := by decide +kernel
theorem tile_27_3 : tile 27 3 = true := by decide +kernel
theorem tile_27_4 : tile 27 4 = true := by decide +kernel
theorem tile_27_5 : tile 27 5 = true := by decide +kernel
theorem tile_27_6 : tile 27 6 = true := by decide +kernel
theorem tile_27_7 : tile 27 7 = true := by decide +kernel
theorem tile_27_8 : tile 27 8 = true := by decide +kernel
theorem tile_27_9 : tile 27 9 = true := by decide +kernel
theorem tile_27_10 : tile 27 10 = true := by decide +kernel
theorem tile_27_11 : tile 27 11 = true := by decide +kernel
theorem tile_27_12 : tile 27 12 = true := by decide +kernel
theorem tile_27_13 : tile 27 13 = true := by decide +kernel
theorem tile_27_14 : tile 27 14 = true := by decide +kernel
theorem tile_27_15 : tile 27 15 = true := by decide +kernel

lemma quarter_27_0 : ∀ j < 4, tile 27 (0+j) = true :=
  four (tile 27) 0 tile_27_0 tile_27_1 tile_27_2 tile_27_3

lemma quarter_27_1 : ∀ j < 4, tile 27 (4+j) = true :=
  four (tile 27) 4 tile_27_4 tile_27_5 tile_27_6 tile_27_7

lemma quarter_27_2 : ∀ j < 4, tile 27 (8+j) = true :=
  four (tile 27) 8 tile_27_8 tile_27_9 tile_27_10 tile_27_11

lemma quarter_27_3 : ∀ j < 4, tile 27 (12+j) = true :=
  four (tile 27) 12 tile_27_12 tile_27_13 tile_27_14 tile_27_15

theorem row_27 : Row 27 :=
  sixteen (tile 27) quarter_27_0 quarter_27_1 quarter_27_2 quarter_27_3

end PachSelection.Orthant.Star
