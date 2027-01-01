module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_34_0 : tile 34 0 = true := by decide +kernel
theorem tile_34_1 : tile 34 1 = true := by decide +kernel
theorem tile_34_2 : tile 34 2 = true := by decide +kernel
theorem tile_34_3 : tile 34 3 = true := by decide +kernel
theorem tile_34_4 : tile 34 4 = true := by decide +kernel
theorem tile_34_5 : tile 34 5 = true := by decide +kernel
theorem tile_34_6 : tile 34 6 = true := by decide +kernel
theorem tile_34_7 : tile 34 7 = true := by decide +kernel
theorem tile_34_8 : tile 34 8 = true := by decide +kernel
theorem tile_34_9 : tile 34 9 = true := by decide +kernel
theorem tile_34_10 : tile 34 10 = true := by decide +kernel
theorem tile_34_11 : tile 34 11 = true := by decide +kernel
theorem tile_34_12 : tile 34 12 = true := by decide +kernel
theorem tile_34_13 : tile 34 13 = true := by decide +kernel
theorem tile_34_14 : tile 34 14 = true := by decide +kernel
theorem tile_34_15 : tile 34 15 = true := by decide +kernel

lemma quarter_34_0 : ∀ j < 4, tile 34 (0+j) = true :=
  four (tile 34) 0 tile_34_0 tile_34_1 tile_34_2 tile_34_3

lemma quarter_34_1 : ∀ j < 4, tile 34 (4+j) = true :=
  four (tile 34) 4 tile_34_4 tile_34_5 tile_34_6 tile_34_7

lemma quarter_34_2 : ∀ j < 4, tile 34 (8+j) = true :=
  four (tile 34) 8 tile_34_8 tile_34_9 tile_34_10 tile_34_11

lemma quarter_34_3 : ∀ j < 4, tile 34 (12+j) = true :=
  four (tile 34) 12 tile_34_12 tile_34_13 tile_34_14 tile_34_15

theorem row_34 : Row 34 :=
  sixteen (tile 34) quarter_34_0 quarter_34_1 quarter_34_2 quarter_34_3

theorem tile_35_0 : tile 35 0 = true := by decide +kernel
theorem tile_35_1 : tile 35 1 = true := by decide +kernel
theorem tile_35_2 : tile 35 2 = true := by decide +kernel
theorem tile_35_3 : tile 35 3 = true := by decide +kernel
theorem tile_35_4 : tile 35 4 = true := by decide +kernel
theorem tile_35_5 : tile 35 5 = true := by decide +kernel
theorem tile_35_6 : tile 35 6 = true := by decide +kernel
theorem tile_35_7 : tile 35 7 = true := by decide +kernel
theorem tile_35_8 : tile 35 8 = true := by decide +kernel
theorem tile_35_9 : tile 35 9 = true := by decide +kernel
theorem tile_35_10 : tile 35 10 = true := by decide +kernel
theorem tile_35_11 : tile 35 11 = true := by decide +kernel
theorem tile_35_12 : tile 35 12 = true := by decide +kernel
theorem tile_35_13 : tile 35 13 = true := by decide +kernel
theorem tile_35_14 : tile 35 14 = true := by decide +kernel
theorem tile_35_15 : tile 35 15 = true := by decide +kernel

lemma quarter_35_0 : ∀ j < 4, tile 35 (0+j) = true :=
  four (tile 35) 0 tile_35_0 tile_35_1 tile_35_2 tile_35_3

lemma quarter_35_1 : ∀ j < 4, tile 35 (4+j) = true :=
  four (tile 35) 4 tile_35_4 tile_35_5 tile_35_6 tile_35_7

lemma quarter_35_2 : ∀ j < 4, tile 35 (8+j) = true :=
  four (tile 35) 8 tile_35_8 tile_35_9 tile_35_10 tile_35_11

lemma quarter_35_3 : ∀ j < 4, tile 35 (12+j) = true :=
  four (tile 35) 12 tile_35_12 tile_35_13 tile_35_14 tile_35_15

theorem row_35 : Row 35 :=
  sixteen (tile 35) quarter_35_0 quarter_35_1 quarter_35_2 quarter_35_3

end PachSelection.Orthant.Star
