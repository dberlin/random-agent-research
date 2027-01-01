module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_38_0 : tile 38 0 = true := by decide +kernel
theorem tile_38_1 : tile 38 1 = true := by decide +kernel
theorem tile_38_2 : tile 38 2 = true := by decide +kernel
theorem tile_38_3 : tile 38 3 = true := by decide +kernel
theorem tile_38_4 : tile 38 4 = true := by decide +kernel
theorem tile_38_5 : tile 38 5 = true := by decide +kernel
theorem tile_38_6 : tile 38 6 = true := by decide +kernel
theorem tile_38_7 : tile 38 7 = true := by decide +kernel
theorem tile_38_8 : tile 38 8 = true := by decide +kernel
theorem tile_38_9 : tile 38 9 = true := by decide +kernel
theorem tile_38_10 : tile 38 10 = true := by decide +kernel
theorem tile_38_11 : tile 38 11 = true := by decide +kernel
theorem tile_38_12 : tile 38 12 = true := by decide +kernel
theorem tile_38_13 : tile 38 13 = true := by decide +kernel
theorem tile_38_14 : tile 38 14 = true := by decide +kernel
theorem tile_38_15 : tile 38 15 = true := by decide +kernel

lemma quarter_38_0 : ∀ j < 4, tile 38 (0+j) = true :=
  four (tile 38) 0 tile_38_0 tile_38_1 tile_38_2 tile_38_3

lemma quarter_38_1 : ∀ j < 4, tile 38 (4+j) = true :=
  four (tile 38) 4 tile_38_4 tile_38_5 tile_38_6 tile_38_7

lemma quarter_38_2 : ∀ j < 4, tile 38 (8+j) = true :=
  four (tile 38) 8 tile_38_8 tile_38_9 tile_38_10 tile_38_11

lemma quarter_38_3 : ∀ j < 4, tile 38 (12+j) = true :=
  four (tile 38) 12 tile_38_12 tile_38_13 tile_38_14 tile_38_15

theorem row_38 : Row 38 :=
  sixteen (tile 38) quarter_38_0 quarter_38_1 quarter_38_2 quarter_38_3

theorem tile_39_0 : tile 39 0 = true := by decide +kernel
theorem tile_39_1 : tile 39 1 = true := by decide +kernel
theorem tile_39_2 : tile 39 2 = true := by decide +kernel
theorem tile_39_3 : tile 39 3 = true := by decide +kernel
theorem tile_39_4 : tile 39 4 = true := by decide +kernel
theorem tile_39_5 : tile 39 5 = true := by decide +kernel
theorem tile_39_6 : tile 39 6 = true := by decide +kernel
theorem tile_39_7 : tile 39 7 = true := by decide +kernel
theorem tile_39_8 : tile 39 8 = true := by decide +kernel
theorem tile_39_9 : tile 39 9 = true := by decide +kernel
theorem tile_39_10 : tile 39 10 = true := by decide +kernel
theorem tile_39_11 : tile 39 11 = true := by decide +kernel
theorem tile_39_12 : tile 39 12 = true := by decide +kernel
theorem tile_39_13 : tile 39 13 = true := by decide +kernel
theorem tile_39_14 : tile 39 14 = true := by decide +kernel
theorem tile_39_15 : tile 39 15 = true := by decide +kernel

lemma quarter_39_0 : ∀ j < 4, tile 39 (0+j) = true :=
  four (tile 39) 0 tile_39_0 tile_39_1 tile_39_2 tile_39_3

lemma quarter_39_1 : ∀ j < 4, tile 39 (4+j) = true :=
  four (tile 39) 4 tile_39_4 tile_39_5 tile_39_6 tile_39_7

lemma quarter_39_2 : ∀ j < 4, tile 39 (8+j) = true :=
  four (tile 39) 8 tile_39_8 tile_39_9 tile_39_10 tile_39_11

lemma quarter_39_3 : ∀ j < 4, tile 39 (12+j) = true :=
  four (tile 39) 12 tile_39_12 tile_39_13 tile_39_14 tile_39_15

theorem row_39 : Row 39 :=
  sixteen (tile 39) quarter_39_0 quarter_39_1 quarter_39_2 quarter_39_3

end PachSelection.Orthant.Star
