module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_36_0 : tile 36 0 = true := by decide +kernel
theorem tile_36_1 : tile 36 1 = true := by decide +kernel
theorem tile_36_2 : tile 36 2 = true := by decide +kernel
theorem tile_36_3 : tile 36 3 = true := by decide +kernel
theorem tile_36_4 : tile 36 4 = true := by decide +kernel
theorem tile_36_5 : tile 36 5 = true := by decide +kernel
theorem tile_36_6 : tile 36 6 = true := by decide +kernel
theorem tile_36_7 : tile 36 7 = true := by decide +kernel
theorem tile_36_8 : tile 36 8 = true := by decide +kernel
theorem tile_36_9 : tile 36 9 = true := by decide +kernel
theorem tile_36_10 : tile 36 10 = true := by decide +kernel
theorem tile_36_11 : tile 36 11 = true := by decide +kernel
theorem tile_36_12 : tile 36 12 = true := by decide +kernel
theorem tile_36_13 : tile 36 13 = true := by decide +kernel
theorem tile_36_14 : tile 36 14 = true := by decide +kernel
theorem tile_36_15 : tile 36 15 = true := by decide +kernel

lemma quarter_36_0 : ∀ j < 4, tile 36 (0+j) = true :=
  four (tile 36) 0 tile_36_0 tile_36_1 tile_36_2 tile_36_3

lemma quarter_36_1 : ∀ j < 4, tile 36 (4+j) = true :=
  four (tile 36) 4 tile_36_4 tile_36_5 tile_36_6 tile_36_7

lemma quarter_36_2 : ∀ j < 4, tile 36 (8+j) = true :=
  four (tile 36) 8 tile_36_8 tile_36_9 tile_36_10 tile_36_11

lemma quarter_36_3 : ∀ j < 4, tile 36 (12+j) = true :=
  four (tile 36) 12 tile_36_12 tile_36_13 tile_36_14 tile_36_15

theorem row_36 : Row 36 :=
  sixteen (tile 36) quarter_36_0 quarter_36_1 quarter_36_2 quarter_36_3

theorem tile_37_0 : tile 37 0 = true := by decide +kernel
theorem tile_37_1 : tile 37 1 = true := by decide +kernel
theorem tile_37_2 : tile 37 2 = true := by decide +kernel
theorem tile_37_3 : tile 37 3 = true := by decide +kernel
theorem tile_37_4 : tile 37 4 = true := by decide +kernel
theorem tile_37_5 : tile 37 5 = true := by decide +kernel
theorem tile_37_6 : tile 37 6 = true := by decide +kernel
theorem tile_37_7 : tile 37 7 = true := by decide +kernel
theorem tile_37_8 : tile 37 8 = true := by decide +kernel
theorem tile_37_9 : tile 37 9 = true := by decide +kernel
theorem tile_37_10 : tile 37 10 = true := by decide +kernel
theorem tile_37_11 : tile 37 11 = true := by decide +kernel
theorem tile_37_12 : tile 37 12 = true := by decide +kernel
theorem tile_37_13 : tile 37 13 = true := by decide +kernel
theorem tile_37_14 : tile 37 14 = true := by decide +kernel
theorem tile_37_15 : tile 37 15 = true := by decide +kernel

lemma quarter_37_0 : ∀ j < 4, tile 37 (0+j) = true :=
  four (tile 37) 0 tile_37_0 tile_37_1 tile_37_2 tile_37_3

lemma quarter_37_1 : ∀ j < 4, tile 37 (4+j) = true :=
  four (tile 37) 4 tile_37_4 tile_37_5 tile_37_6 tile_37_7

lemma quarter_37_2 : ∀ j < 4, tile 37 (8+j) = true :=
  four (tile 37) 8 tile_37_8 tile_37_9 tile_37_10 tile_37_11

lemma quarter_37_3 : ∀ j < 4, tile 37 (12+j) = true :=
  four (tile 37) 12 tile_37_12 tile_37_13 tile_37_14 tile_37_15

theorem row_37 : Row 37 :=
  sixteen (tile 37) quarter_37_0 quarter_37_1 quarter_37_2 quarter_37_3

end PachSelection.Orthant.Star
