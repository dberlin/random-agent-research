module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_18_0 : tile 18 0 = true := by decide +kernel
theorem tile_18_1 : tile 18 1 = true := by decide +kernel
theorem tile_18_2 : tile 18 2 = true := by decide +kernel
theorem tile_18_3 : tile 18 3 = true := by decide +kernel
theorem tile_18_4 : tile 18 4 = true := by decide +kernel
theorem tile_18_5 : tile 18 5 = true := by decide +kernel
theorem tile_18_6 : tile 18 6 = true := by decide +kernel
theorem tile_18_7 : tile 18 7 = true := by decide +kernel
theorem tile_18_8 : tile 18 8 = true := by decide +kernel
theorem tile_18_9 : tile 18 9 = true := by decide +kernel
theorem tile_18_10 : tile 18 10 = true := by decide +kernel
theorem tile_18_11 : tile 18 11 = true := by decide +kernel
theorem tile_18_12 : tile 18 12 = true := by decide +kernel
theorem tile_18_13 : tile 18 13 = true := by decide +kernel
theorem tile_18_14 : tile 18 14 = true := by decide +kernel
theorem tile_18_15 : tile 18 15 = true := by decide +kernel

lemma quarter_18_0 : ∀ j < 4, tile 18 (0+j) = true :=
  four (tile 18) 0 tile_18_0 tile_18_1 tile_18_2 tile_18_3

lemma quarter_18_1 : ∀ j < 4, tile 18 (4+j) = true :=
  four (tile 18) 4 tile_18_4 tile_18_5 tile_18_6 tile_18_7

lemma quarter_18_2 : ∀ j < 4, tile 18 (8+j) = true :=
  four (tile 18) 8 tile_18_8 tile_18_9 tile_18_10 tile_18_11

lemma quarter_18_3 : ∀ j < 4, tile 18 (12+j) = true :=
  four (tile 18) 12 tile_18_12 tile_18_13 tile_18_14 tile_18_15

theorem row_18 : Row 18 :=
  sixteen (tile 18) quarter_18_0 quarter_18_1 quarter_18_2 quarter_18_3

theorem tile_19_0 : tile 19 0 = true := by decide +kernel
theorem tile_19_1 : tile 19 1 = true := by decide +kernel
theorem tile_19_2 : tile 19 2 = true := by decide +kernel
theorem tile_19_3 : tile 19 3 = true := by decide +kernel
theorem tile_19_4 : tile 19 4 = true := by decide +kernel
theorem tile_19_5 : tile 19 5 = true := by decide +kernel
theorem tile_19_6 : tile 19 6 = true := by decide +kernel
theorem tile_19_7 : tile 19 7 = true := by decide +kernel
theorem tile_19_8 : tile 19 8 = true := by decide +kernel
theorem tile_19_9 : tile 19 9 = true := by decide +kernel
theorem tile_19_10 : tile 19 10 = true := by decide +kernel
theorem tile_19_11 : tile 19 11 = true := by decide +kernel
theorem tile_19_12 : tile 19 12 = true := by decide +kernel
theorem tile_19_13 : tile 19 13 = true := by decide +kernel
theorem tile_19_14 : tile 19 14 = true := by decide +kernel
theorem tile_19_15 : tile 19 15 = true := by decide +kernel

lemma quarter_19_0 : ∀ j < 4, tile 19 (0+j) = true :=
  four (tile 19) 0 tile_19_0 tile_19_1 tile_19_2 tile_19_3

lemma quarter_19_1 : ∀ j < 4, tile 19 (4+j) = true :=
  four (tile 19) 4 tile_19_4 tile_19_5 tile_19_6 tile_19_7

lemma quarter_19_2 : ∀ j < 4, tile 19 (8+j) = true :=
  four (tile 19) 8 tile_19_8 tile_19_9 tile_19_10 tile_19_11

lemma quarter_19_3 : ∀ j < 4, tile 19 (12+j) = true :=
  four (tile 19) 12 tile_19_12 tile_19_13 tile_19_14 tile_19_15

theorem row_19 : Row 19 :=
  sixteen (tile 19) quarter_19_0 quarter_19_1 quarter_19_2 quarter_19_3

end PachSelection.Orthant.Star
