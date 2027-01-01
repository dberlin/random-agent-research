module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_84_0 : tile 84 0 = true := by decide +kernel
theorem tile_84_1 : tile 84 1 = true := by decide +kernel
theorem tile_84_2 : tile 84 2 = true := by decide +kernel
theorem tile_84_3 : tile 84 3 = true := by decide +kernel
theorem tile_84_4 : tile 84 4 = true := by decide +kernel
theorem tile_84_5 : tile 84 5 = true := by decide +kernel
theorem tile_84_6 : tile 84 6 = true := by decide +kernel
theorem tile_84_7 : tile 84 7 = true := by decide +kernel
theorem tile_84_8 : tile 84 8 = true := by decide +kernel
theorem tile_84_9 : tile 84 9 = true := by decide +kernel
theorem tile_84_10 : tile 84 10 = true := by decide +kernel
theorem tile_84_11 : tile 84 11 = true := by decide +kernel
theorem tile_84_12 : tile 84 12 = true := by decide +kernel
theorem tile_84_13 : tile 84 13 = true := by decide +kernel
theorem tile_84_14 : tile 84 14 = true := by decide +kernel
theorem tile_84_15 : tile 84 15 = true := by decide +kernel

lemma quarter_84_0 : ∀ j < 4, tile 84 (0+j) = true :=
  four (tile 84) 0 tile_84_0 tile_84_1 tile_84_2 tile_84_3

lemma quarter_84_1 : ∀ j < 4, tile 84 (4+j) = true :=
  four (tile 84) 4 tile_84_4 tile_84_5 tile_84_6 tile_84_7

lemma quarter_84_2 : ∀ j < 4, tile 84 (8+j) = true :=
  four (tile 84) 8 tile_84_8 tile_84_9 tile_84_10 tile_84_11

lemma quarter_84_3 : ∀ j < 4, tile 84 (12+j) = true :=
  four (tile 84) 12 tile_84_12 tile_84_13 tile_84_14 tile_84_15

theorem row_84 : Row 84 :=
  sixteen (tile 84) quarter_84_0 quarter_84_1 quarter_84_2 quarter_84_3

theorem tile_85_0 : tile 85 0 = true := by decide +kernel
theorem tile_85_1 : tile 85 1 = true := by decide +kernel
theorem tile_85_2 : tile 85 2 = true := by decide +kernel
theorem tile_85_3 : tile 85 3 = true := by decide +kernel
theorem tile_85_4 : tile 85 4 = true := by decide +kernel
theorem tile_85_5 : tile 85 5 = true := by decide +kernel
theorem tile_85_6 : tile 85 6 = true := by decide +kernel
theorem tile_85_7 : tile 85 7 = true := by decide +kernel
theorem tile_85_8 : tile 85 8 = true := by decide +kernel
theorem tile_85_9 : tile 85 9 = true := by decide +kernel
theorem tile_85_10 : tile 85 10 = true := by decide +kernel
theorem tile_85_11 : tile 85 11 = true := by decide +kernel
theorem tile_85_12 : tile 85 12 = true := by decide +kernel
theorem tile_85_13 : tile 85 13 = true := by decide +kernel
theorem tile_85_14 : tile 85 14 = true := by decide +kernel
theorem tile_85_15 : tile 85 15 = true := by decide +kernel

lemma quarter_85_0 : ∀ j < 4, tile 85 (0+j) = true :=
  four (tile 85) 0 tile_85_0 tile_85_1 tile_85_2 tile_85_3

lemma quarter_85_1 : ∀ j < 4, tile 85 (4+j) = true :=
  four (tile 85) 4 tile_85_4 tile_85_5 tile_85_6 tile_85_7

lemma quarter_85_2 : ∀ j < 4, tile 85 (8+j) = true :=
  four (tile 85) 8 tile_85_8 tile_85_9 tile_85_10 tile_85_11

lemma quarter_85_3 : ∀ j < 4, tile 85 (12+j) = true :=
  four (tile 85) 12 tile_85_12 tile_85_13 tile_85_14 tile_85_15

theorem row_85 : Row 85 :=
  sixteen (tile 85) quarter_85_0 quarter_85_1 quarter_85_2 quarter_85_3

end PachSelection.Orthant.Star
