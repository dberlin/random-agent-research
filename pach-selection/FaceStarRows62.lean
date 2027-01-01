module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_62_0 : tile 62 0 = true := by decide +kernel
theorem tile_62_1 : tile 62 1 = true := by decide +kernel
theorem tile_62_2 : tile 62 2 = true := by decide +kernel
theorem tile_62_3 : tile 62 3 = true := by decide +kernel
theorem tile_62_4 : tile 62 4 = true := by decide +kernel
theorem tile_62_5 : tile 62 5 = true := by decide +kernel
theorem tile_62_6 : tile 62 6 = true := by decide +kernel
theorem tile_62_7 : tile 62 7 = true := by decide +kernel
theorem tile_62_8 : tile 62 8 = true := by decide +kernel
theorem tile_62_9 : tile 62 9 = true := by decide +kernel
theorem tile_62_10 : tile 62 10 = true := by decide +kernel
theorem tile_62_11 : tile 62 11 = true := by decide +kernel
theorem tile_62_12 : tile 62 12 = true := by decide +kernel
theorem tile_62_13 : tile 62 13 = true := by decide +kernel
theorem tile_62_14 : tile 62 14 = true := by decide +kernel
theorem tile_62_15 : tile 62 15 = true := by decide +kernel

lemma quarter_62_0 : ∀ j < 4, tile 62 (0+j) = true :=
  four (tile 62) 0 tile_62_0 tile_62_1 tile_62_2 tile_62_3

lemma quarter_62_1 : ∀ j < 4, tile 62 (4+j) = true :=
  four (tile 62) 4 tile_62_4 tile_62_5 tile_62_6 tile_62_7

lemma quarter_62_2 : ∀ j < 4, tile 62 (8+j) = true :=
  four (tile 62) 8 tile_62_8 tile_62_9 tile_62_10 tile_62_11

lemma quarter_62_3 : ∀ j < 4, tile 62 (12+j) = true :=
  four (tile 62) 12 tile_62_12 tile_62_13 tile_62_14 tile_62_15

theorem row_62 : Row 62 :=
  sixteen (tile 62) quarter_62_0 quarter_62_1 quarter_62_2 quarter_62_3

theorem tile_63_0 : tile 63 0 = true := by decide +kernel
theorem tile_63_1 : tile 63 1 = true := by decide +kernel
theorem tile_63_2 : tile 63 2 = true := by decide +kernel
theorem tile_63_3 : tile 63 3 = true := by decide +kernel
theorem tile_63_4 : tile 63 4 = true := by decide +kernel
theorem tile_63_5 : tile 63 5 = true := by decide +kernel
theorem tile_63_6 : tile 63 6 = true := by decide +kernel
theorem tile_63_7 : tile 63 7 = true := by decide +kernel
theorem tile_63_8 : tile 63 8 = true := by decide +kernel
theorem tile_63_9 : tile 63 9 = true := by decide +kernel
theorem tile_63_10 : tile 63 10 = true := by decide +kernel
theorem tile_63_11 : tile 63 11 = true := by decide +kernel
theorem tile_63_12 : tile 63 12 = true := by decide +kernel
theorem tile_63_13 : tile 63 13 = true := by decide +kernel
theorem tile_63_14 : tile 63 14 = true := by decide +kernel
theorem tile_63_15 : tile 63 15 = true := by decide +kernel

lemma quarter_63_0 : ∀ j < 4, tile 63 (0+j) = true :=
  four (tile 63) 0 tile_63_0 tile_63_1 tile_63_2 tile_63_3

lemma quarter_63_1 : ∀ j < 4, tile 63 (4+j) = true :=
  four (tile 63) 4 tile_63_4 tile_63_5 tile_63_6 tile_63_7

lemma quarter_63_2 : ∀ j < 4, tile 63 (8+j) = true :=
  four (tile 63) 8 tile_63_8 tile_63_9 tile_63_10 tile_63_11

lemma quarter_63_3 : ∀ j < 4, tile 63 (12+j) = true :=
  four (tile 63) 12 tile_63_12 tile_63_13 tile_63_14 tile_63_15

theorem row_63 : Row 63 :=
  sixteen (tile 63) quarter_63_0 quarter_63_1 quarter_63_2 quarter_63_3

end PachSelection.Orthant.Star
