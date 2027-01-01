module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_72_0 : tile 72 0 = true := by decide +kernel
theorem tile_72_1 : tile 72 1 = true := by decide +kernel
theorem tile_72_2 : tile 72 2 = true := by decide +kernel
theorem tile_72_3 : tile 72 3 = true := by decide +kernel
theorem tile_72_4 : tile 72 4 = true := by decide +kernel
theorem tile_72_5 : tile 72 5 = true := by decide +kernel
theorem tile_72_6 : tile 72 6 = true := by decide +kernel
theorem tile_72_7 : tile 72 7 = true := by decide +kernel
theorem tile_72_8 : tile 72 8 = true := by decide +kernel
theorem tile_72_9 : tile 72 9 = true := by decide +kernel
theorem tile_72_10 : tile 72 10 = true := by decide +kernel
theorem tile_72_11 : tile 72 11 = true := by decide +kernel
theorem tile_72_12 : tile 72 12 = true := by decide +kernel
theorem tile_72_13 : tile 72 13 = true := by decide +kernel
theorem tile_72_14 : tile 72 14 = true := by decide +kernel
theorem tile_72_15 : tile 72 15 = true := by decide +kernel

lemma quarter_72_0 : ∀ j < 4, tile 72 (0+j) = true :=
  four (tile 72) 0 tile_72_0 tile_72_1 tile_72_2 tile_72_3

lemma quarter_72_1 : ∀ j < 4, tile 72 (4+j) = true :=
  four (tile 72) 4 tile_72_4 tile_72_5 tile_72_6 tile_72_7

lemma quarter_72_2 : ∀ j < 4, tile 72 (8+j) = true :=
  four (tile 72) 8 tile_72_8 tile_72_9 tile_72_10 tile_72_11

lemma quarter_72_3 : ∀ j < 4, tile 72 (12+j) = true :=
  four (tile 72) 12 tile_72_12 tile_72_13 tile_72_14 tile_72_15

theorem row_72 : Row 72 :=
  sixteen (tile 72) quarter_72_0 quarter_72_1 quarter_72_2 quarter_72_3

theorem tile_73_0 : tile 73 0 = true := by decide +kernel
theorem tile_73_1 : tile 73 1 = true := by decide +kernel
theorem tile_73_2 : tile 73 2 = true := by decide +kernel
theorem tile_73_3 : tile 73 3 = true := by decide +kernel
theorem tile_73_4 : tile 73 4 = true := by decide +kernel
theorem tile_73_5 : tile 73 5 = true := by decide +kernel
theorem tile_73_6 : tile 73 6 = true := by decide +kernel
theorem tile_73_7 : tile 73 7 = true := by decide +kernel
theorem tile_73_8 : tile 73 8 = true := by decide +kernel
theorem tile_73_9 : tile 73 9 = true := by decide +kernel
theorem tile_73_10 : tile 73 10 = true := by decide +kernel
theorem tile_73_11 : tile 73 11 = true := by decide +kernel
theorem tile_73_12 : tile 73 12 = true := by decide +kernel
theorem tile_73_13 : tile 73 13 = true := by decide +kernel
theorem tile_73_14 : tile 73 14 = true := by decide +kernel
theorem tile_73_15 : tile 73 15 = true := by decide +kernel

lemma quarter_73_0 : ∀ j < 4, tile 73 (0+j) = true :=
  four (tile 73) 0 tile_73_0 tile_73_1 tile_73_2 tile_73_3

lemma quarter_73_1 : ∀ j < 4, tile 73 (4+j) = true :=
  four (tile 73) 4 tile_73_4 tile_73_5 tile_73_6 tile_73_7

lemma quarter_73_2 : ∀ j < 4, tile 73 (8+j) = true :=
  four (tile 73) 8 tile_73_8 tile_73_9 tile_73_10 tile_73_11

lemma quarter_73_3 : ∀ j < 4, tile 73 (12+j) = true :=
  four (tile 73) 12 tile_73_12 tile_73_13 tile_73_14 tile_73_15

theorem row_73 : Row 73 :=
  sixteen (tile 73) quarter_73_0 quarter_73_1 quarter_73_2 quarter_73_3

end PachSelection.Orthant.Star
