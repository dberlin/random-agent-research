module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_30_0 : tile 30 0 = true := by decide +kernel
theorem tile_30_1 : tile 30 1 = true := by decide +kernel
theorem tile_30_2 : tile 30 2 = true := by decide +kernel
theorem tile_30_3 : tile 30 3 = true := by decide +kernel
theorem tile_30_4 : tile 30 4 = true := by decide +kernel
theorem tile_30_5 : tile 30 5 = true := by decide +kernel
theorem tile_30_6 : tile 30 6 = true := by decide +kernel
theorem tile_30_7 : tile 30 7 = true := by decide +kernel
theorem tile_30_8 : tile 30 8 = true := by decide +kernel
theorem tile_30_9 : tile 30 9 = true := by decide +kernel
theorem tile_30_10 : tile 30 10 = true := by decide +kernel
theorem tile_30_11 : tile 30 11 = true := by decide +kernel
theorem tile_30_12 : tile 30 12 = true := by decide +kernel
theorem tile_30_13 : tile 30 13 = true := by decide +kernel
theorem tile_30_14 : tile 30 14 = true := by decide +kernel
theorem tile_30_15 : tile 30 15 = true := by decide +kernel

lemma quarter_30_0 : ∀ j < 4, tile 30 (0+j) = true :=
  four (tile 30) 0 tile_30_0 tile_30_1 tile_30_2 tile_30_3

lemma quarter_30_1 : ∀ j < 4, tile 30 (4+j) = true :=
  four (tile 30) 4 tile_30_4 tile_30_5 tile_30_6 tile_30_7

lemma quarter_30_2 : ∀ j < 4, tile 30 (8+j) = true :=
  four (tile 30) 8 tile_30_8 tile_30_9 tile_30_10 tile_30_11

lemma quarter_30_3 : ∀ j < 4, tile 30 (12+j) = true :=
  four (tile 30) 12 tile_30_12 tile_30_13 tile_30_14 tile_30_15

theorem row_30 : Row 30 :=
  sixteen (tile 30) quarter_30_0 quarter_30_1 quarter_30_2 quarter_30_3

theorem tile_31_0 : tile 31 0 = true := by decide +kernel
theorem tile_31_1 : tile 31 1 = true := by decide +kernel
theorem tile_31_2 : tile 31 2 = true := by decide +kernel
theorem tile_31_3 : tile 31 3 = true := by decide +kernel
theorem tile_31_4 : tile 31 4 = true := by decide +kernel
theorem tile_31_5 : tile 31 5 = true := by decide +kernel
theorem tile_31_6 : tile 31 6 = true := by decide +kernel
theorem tile_31_7 : tile 31 7 = true := by decide +kernel
theorem tile_31_8 : tile 31 8 = true := by decide +kernel
theorem tile_31_9 : tile 31 9 = true := by decide +kernel
theorem tile_31_10 : tile 31 10 = true := by decide +kernel
theorem tile_31_11 : tile 31 11 = true := by decide +kernel
theorem tile_31_12 : tile 31 12 = true := by decide +kernel
theorem tile_31_13 : tile 31 13 = true := by decide +kernel
theorem tile_31_14 : tile 31 14 = true := by decide +kernel
theorem tile_31_15 : tile 31 15 = true := by decide +kernel

lemma quarter_31_0 : ∀ j < 4, tile 31 (0+j) = true :=
  four (tile 31) 0 tile_31_0 tile_31_1 tile_31_2 tile_31_3

lemma quarter_31_1 : ∀ j < 4, tile 31 (4+j) = true :=
  four (tile 31) 4 tile_31_4 tile_31_5 tile_31_6 tile_31_7

lemma quarter_31_2 : ∀ j < 4, tile 31 (8+j) = true :=
  four (tile 31) 8 tile_31_8 tile_31_9 tile_31_10 tile_31_11

lemma quarter_31_3 : ∀ j < 4, tile 31 (12+j) = true :=
  four (tile 31) 12 tile_31_12 tile_31_13 tile_31_14 tile_31_15

theorem row_31 : Row 31 :=
  sixteen (tile 31) quarter_31_0 quarter_31_1 quarter_31_2 quarter_31_3

end PachSelection.Orthant.Star
