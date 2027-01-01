module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_96_0 : tile 96 0 = true := by decide +kernel
theorem tile_96_1 : tile 96 1 = true := by decide +kernel
theorem tile_96_2 : tile 96 2 = true := by decide +kernel
theorem tile_96_3 : tile 96 3 = true := by decide +kernel
theorem tile_96_4 : tile 96 4 = true := by decide +kernel
theorem tile_96_5 : tile 96 5 = true := by decide +kernel
theorem tile_96_6 : tile 96 6 = true := by decide +kernel
theorem tile_96_7 : tile 96 7 = true := by decide +kernel
theorem tile_96_8 : tile 96 8 = true := by decide +kernel
theorem tile_96_9 : tile 96 9 = true := by decide +kernel
theorem tile_96_10 : tile 96 10 = true := by decide +kernel
theorem tile_96_11 : tile 96 11 = true := by decide +kernel
theorem tile_96_12 : tile 96 12 = true := by decide +kernel
theorem tile_96_13 : tile 96 13 = true := by decide +kernel
theorem tile_96_14 : tile 96 14 = true := by decide +kernel
theorem tile_96_15 : tile 96 15 = true := by decide +kernel

lemma quarter_96_0 : ∀ j < 4, tile 96 (0+j) = true :=
  four (tile 96) 0 tile_96_0 tile_96_1 tile_96_2 tile_96_3

lemma quarter_96_1 : ∀ j < 4, tile 96 (4+j) = true :=
  four (tile 96) 4 tile_96_4 tile_96_5 tile_96_6 tile_96_7

lemma quarter_96_2 : ∀ j < 4, tile 96 (8+j) = true :=
  four (tile 96) 8 tile_96_8 tile_96_9 tile_96_10 tile_96_11

lemma quarter_96_3 : ∀ j < 4, tile 96 (12+j) = true :=
  four (tile 96) 12 tile_96_12 tile_96_13 tile_96_14 tile_96_15

theorem row_96 : Row 96 :=
  sixteen (tile 96) quarter_96_0 quarter_96_1 quarter_96_2 quarter_96_3

theorem tile_97_0 : tile 97 0 = true := by decide +kernel
theorem tile_97_1 : tile 97 1 = true := by decide +kernel
theorem tile_97_2 : tile 97 2 = true := by decide +kernel
theorem tile_97_3 : tile 97 3 = true := by decide +kernel
theorem tile_97_4 : tile 97 4 = true := by decide +kernel
theorem tile_97_5 : tile 97 5 = true := by decide +kernel
theorem tile_97_6 : tile 97 6 = true := by decide +kernel
theorem tile_97_7 : tile 97 7 = true := by decide +kernel
theorem tile_97_8 : tile 97 8 = true := by decide +kernel
theorem tile_97_9 : tile 97 9 = true := by decide +kernel
theorem tile_97_10 : tile 97 10 = true := by decide +kernel
theorem tile_97_11 : tile 97 11 = true := by decide +kernel
theorem tile_97_12 : tile 97 12 = true := by decide +kernel
theorem tile_97_13 : tile 97 13 = true := by decide +kernel
theorem tile_97_14 : tile 97 14 = true := by decide +kernel
theorem tile_97_15 : tile 97 15 = true := by decide +kernel

lemma quarter_97_0 : ∀ j < 4, tile 97 (0+j) = true :=
  four (tile 97) 0 tile_97_0 tile_97_1 tile_97_2 tile_97_3

lemma quarter_97_1 : ∀ j < 4, tile 97 (4+j) = true :=
  four (tile 97) 4 tile_97_4 tile_97_5 tile_97_6 tile_97_7

lemma quarter_97_2 : ∀ j < 4, tile 97 (8+j) = true :=
  four (tile 97) 8 tile_97_8 tile_97_9 tile_97_10 tile_97_11

lemma quarter_97_3 : ∀ j < 4, tile 97 (12+j) = true :=
  four (tile 97) 12 tile_97_12 tile_97_13 tile_97_14 tile_97_15

theorem row_97 : Row 97 :=
  sixteen (tile 97) quarter_97_0 quarter_97_1 quarter_97_2 quarter_97_3

end PachSelection.Orthant.Star
