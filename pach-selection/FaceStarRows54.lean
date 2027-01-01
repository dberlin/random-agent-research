module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_54_0 : tile 54 0 = true := by decide +kernel
theorem tile_54_1 : tile 54 1 = true := by decide +kernel
theorem tile_54_2 : tile 54 2 = true := by decide +kernel
theorem tile_54_3 : tile 54 3 = true := by decide +kernel
theorem tile_54_4 : tile 54 4 = true := by decide +kernel
theorem tile_54_5 : tile 54 5 = true := by decide +kernel
theorem tile_54_6 : tile 54 6 = true := by decide +kernel
theorem tile_54_7 : tile 54 7 = true := by decide +kernel
theorem tile_54_8 : tile 54 8 = true := by decide +kernel
theorem tile_54_9 : tile 54 9 = true := by decide +kernel
theorem tile_54_10 : tile 54 10 = true := by decide +kernel
theorem tile_54_11 : tile 54 11 = true := by decide +kernel
theorem tile_54_12 : tile 54 12 = true := by decide +kernel
theorem tile_54_13 : tile 54 13 = true := by decide +kernel
theorem tile_54_14 : tile 54 14 = true := by decide +kernel
theorem tile_54_15 : tile 54 15 = true := by decide +kernel

lemma quarter_54_0 : ∀ j < 4, tile 54 (0+j) = true :=
  four (tile 54) 0 tile_54_0 tile_54_1 tile_54_2 tile_54_3

lemma quarter_54_1 : ∀ j < 4, tile 54 (4+j) = true :=
  four (tile 54) 4 tile_54_4 tile_54_5 tile_54_6 tile_54_7

lemma quarter_54_2 : ∀ j < 4, tile 54 (8+j) = true :=
  four (tile 54) 8 tile_54_8 tile_54_9 tile_54_10 tile_54_11

lemma quarter_54_3 : ∀ j < 4, tile 54 (12+j) = true :=
  four (tile 54) 12 tile_54_12 tile_54_13 tile_54_14 tile_54_15

theorem row_54 : Row 54 :=
  sixteen (tile 54) quarter_54_0 quarter_54_1 quarter_54_2 quarter_54_3

theorem tile_55_0 : tile 55 0 = true := by decide +kernel
theorem tile_55_1 : tile 55 1 = true := by decide +kernel
theorem tile_55_2 : tile 55 2 = true := by decide +kernel
theorem tile_55_3 : tile 55 3 = true := by decide +kernel
theorem tile_55_4 : tile 55 4 = true := by decide +kernel
theorem tile_55_5 : tile 55 5 = true := by decide +kernel
theorem tile_55_6 : tile 55 6 = true := by decide +kernel
theorem tile_55_7 : tile 55 7 = true := by decide +kernel
theorem tile_55_8 : tile 55 8 = true := by decide +kernel
theorem tile_55_9 : tile 55 9 = true := by decide +kernel
theorem tile_55_10 : tile 55 10 = true := by decide +kernel
theorem tile_55_11 : tile 55 11 = true := by decide +kernel
theorem tile_55_12 : tile 55 12 = true := by decide +kernel
theorem tile_55_13 : tile 55 13 = true := by decide +kernel
theorem tile_55_14 : tile 55 14 = true := by decide +kernel
theorem tile_55_15 : tile 55 15 = true := by decide +kernel

lemma quarter_55_0 : ∀ j < 4, tile 55 (0+j) = true :=
  four (tile 55) 0 tile_55_0 tile_55_1 tile_55_2 tile_55_3

lemma quarter_55_1 : ∀ j < 4, tile 55 (4+j) = true :=
  four (tile 55) 4 tile_55_4 tile_55_5 tile_55_6 tile_55_7

lemma quarter_55_2 : ∀ j < 4, tile 55 (8+j) = true :=
  four (tile 55) 8 tile_55_8 tile_55_9 tile_55_10 tile_55_11

lemma quarter_55_3 : ∀ j < 4, tile 55 (12+j) = true :=
  four (tile 55) 12 tile_55_12 tile_55_13 tile_55_14 tile_55_15

theorem row_55 : Row 55 :=
  sixteen (tile 55) quarter_55_0 quarter_55_1 quarter_55_2 quarter_55_3

end PachSelection.Orthant.Star
