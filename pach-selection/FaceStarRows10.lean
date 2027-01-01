module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_10_0 : tile 10 0 = true := by decide +kernel
theorem tile_10_1 : tile 10 1 = true := by decide +kernel
theorem tile_10_2 : tile 10 2 = true := by decide +kernel
theorem tile_10_3 : tile 10 3 = true := by decide +kernel
theorem tile_10_4 : tile 10 4 = true := by decide +kernel
theorem tile_10_5 : tile 10 5 = true := by decide +kernel
theorem tile_10_6 : tile 10 6 = true := by decide +kernel
theorem tile_10_7 : tile 10 7 = true := by decide +kernel
theorem tile_10_8 : tile 10 8 = true := by decide +kernel
theorem tile_10_9 : tile 10 9 = true := by decide +kernel
theorem tile_10_10 : tile 10 10 = true := by decide +kernel
theorem tile_10_11 : tile 10 11 = true := by decide +kernel
theorem tile_10_12 : tile 10 12 = true := by decide +kernel
theorem tile_10_13 : tile 10 13 = true := by decide +kernel
theorem tile_10_14 : tile 10 14 = true := by decide +kernel
theorem tile_10_15 : tile 10 15 = true := by decide +kernel

lemma quarter_10_0 : ∀ j < 4, tile 10 (0+j) = true :=
  four (tile 10) 0 tile_10_0 tile_10_1 tile_10_2 tile_10_3

lemma quarter_10_1 : ∀ j < 4, tile 10 (4+j) = true :=
  four (tile 10) 4 tile_10_4 tile_10_5 tile_10_6 tile_10_7

lemma quarter_10_2 : ∀ j < 4, tile 10 (8+j) = true :=
  four (tile 10) 8 tile_10_8 tile_10_9 tile_10_10 tile_10_11

lemma quarter_10_3 : ∀ j < 4, tile 10 (12+j) = true :=
  four (tile 10) 12 tile_10_12 tile_10_13 tile_10_14 tile_10_15

theorem row_10 : Row 10 :=
  sixteen (tile 10) quarter_10_0 quarter_10_1 quarter_10_2 quarter_10_3

theorem tile_11_0 : tile 11 0 = true := by decide +kernel
theorem tile_11_1 : tile 11 1 = true := by decide +kernel
theorem tile_11_2 : tile 11 2 = true := by decide +kernel
theorem tile_11_3 : tile 11 3 = true := by decide +kernel
theorem tile_11_4 : tile 11 4 = true := by decide +kernel
theorem tile_11_5 : tile 11 5 = true := by decide +kernel
theorem tile_11_6 : tile 11 6 = true := by decide +kernel
theorem tile_11_7 : tile 11 7 = true := by decide +kernel
theorem tile_11_8 : tile 11 8 = true := by decide +kernel
theorem tile_11_9 : tile 11 9 = true := by decide +kernel
theorem tile_11_10 : tile 11 10 = true := by decide +kernel
theorem tile_11_11 : tile 11 11 = true := by decide +kernel
theorem tile_11_12 : tile 11 12 = true := by decide +kernel
theorem tile_11_13 : tile 11 13 = true := by decide +kernel
theorem tile_11_14 : tile 11 14 = true := by decide +kernel
theorem tile_11_15 : tile 11 15 = true := by decide +kernel

lemma quarter_11_0 : ∀ j < 4, tile 11 (0+j) = true :=
  four (tile 11) 0 tile_11_0 tile_11_1 tile_11_2 tile_11_3

lemma quarter_11_1 : ∀ j < 4, tile 11 (4+j) = true :=
  four (tile 11) 4 tile_11_4 tile_11_5 tile_11_6 tile_11_7

lemma quarter_11_2 : ∀ j < 4, tile 11 (8+j) = true :=
  four (tile 11) 8 tile_11_8 tile_11_9 tile_11_10 tile_11_11

lemma quarter_11_3 : ∀ j < 4, tile 11 (12+j) = true :=
  four (tile 11) 12 tile_11_12 tile_11_13 tile_11_14 tile_11_15

theorem row_11 : Row 11 :=
  sixteen (tile 11) quarter_11_0 quarter_11_1 quarter_11_2 quarter_11_3

end PachSelection.Orthant.Star
