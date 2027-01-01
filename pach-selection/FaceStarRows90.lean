module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_90_0 : tile 90 0 = true := by decide +kernel
theorem tile_90_1 : tile 90 1 = true := by decide +kernel
theorem tile_90_2 : tile 90 2 = true := by decide +kernel
theorem tile_90_3 : tile 90 3 = true := by decide +kernel
theorem tile_90_4 : tile 90 4 = true := by decide +kernel
theorem tile_90_5 : tile 90 5 = true := by decide +kernel
theorem tile_90_6 : tile 90 6 = true := by decide +kernel
theorem tile_90_7 : tile 90 7 = true := by decide +kernel
theorem tile_90_8 : tile 90 8 = true := by decide +kernel
theorem tile_90_9 : tile 90 9 = true := by decide +kernel
theorem tile_90_10 : tile 90 10 = true := by decide +kernel
theorem tile_90_11 : tile 90 11 = true := by decide +kernel
theorem tile_90_12 : tile 90 12 = true := by decide +kernel
theorem tile_90_13 : tile 90 13 = true := by decide +kernel
theorem tile_90_14 : tile 90 14 = true := by decide +kernel
theorem tile_90_15 : tile 90 15 = true := by decide +kernel

lemma quarter_90_0 : ∀ j < 4, tile 90 (0+j) = true :=
  four (tile 90) 0 tile_90_0 tile_90_1 tile_90_2 tile_90_3

lemma quarter_90_1 : ∀ j < 4, tile 90 (4+j) = true :=
  four (tile 90) 4 tile_90_4 tile_90_5 tile_90_6 tile_90_7

lemma quarter_90_2 : ∀ j < 4, tile 90 (8+j) = true :=
  four (tile 90) 8 tile_90_8 tile_90_9 tile_90_10 tile_90_11

lemma quarter_90_3 : ∀ j < 4, tile 90 (12+j) = true :=
  four (tile 90) 12 tile_90_12 tile_90_13 tile_90_14 tile_90_15

theorem row_90 : Row 90 :=
  sixteen (tile 90) quarter_90_0 quarter_90_1 quarter_90_2 quarter_90_3

theorem tile_91_0 : tile 91 0 = true := by decide +kernel
theorem tile_91_1 : tile 91 1 = true := by decide +kernel
theorem tile_91_2 : tile 91 2 = true := by decide +kernel
theorem tile_91_3 : tile 91 3 = true := by decide +kernel
theorem tile_91_4 : tile 91 4 = true := by decide +kernel
theorem tile_91_5 : tile 91 5 = true := by decide +kernel
theorem tile_91_6 : tile 91 6 = true := by decide +kernel
theorem tile_91_7 : tile 91 7 = true := by decide +kernel
theorem tile_91_8 : tile 91 8 = true := by decide +kernel
theorem tile_91_9 : tile 91 9 = true := by decide +kernel
theorem tile_91_10 : tile 91 10 = true := by decide +kernel
theorem tile_91_11 : tile 91 11 = true := by decide +kernel
theorem tile_91_12 : tile 91 12 = true := by decide +kernel
theorem tile_91_13 : tile 91 13 = true := by decide +kernel
theorem tile_91_14 : tile 91 14 = true := by decide +kernel
theorem tile_91_15 : tile 91 15 = true := by decide +kernel

lemma quarter_91_0 : ∀ j < 4, tile 91 (0+j) = true :=
  four (tile 91) 0 tile_91_0 tile_91_1 tile_91_2 tile_91_3

lemma quarter_91_1 : ∀ j < 4, tile 91 (4+j) = true :=
  four (tile 91) 4 tile_91_4 tile_91_5 tile_91_6 tile_91_7

lemma quarter_91_2 : ∀ j < 4, tile 91 (8+j) = true :=
  four (tile 91) 8 tile_91_8 tile_91_9 tile_91_10 tile_91_11

lemma quarter_91_3 : ∀ j < 4, tile 91 (12+j) = true :=
  four (tile 91) 12 tile_91_12 tile_91_13 tile_91_14 tile_91_15

theorem row_91 : Row 91 :=
  sixteen (tile 91) quarter_91_0 quarter_91_1 quarter_91_2 quarter_91_3

end PachSelection.Orthant.Star
