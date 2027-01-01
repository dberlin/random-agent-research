module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_50_0 : tile 50 0 = true := by decide +kernel
theorem tile_50_1 : tile 50 1 = true := by decide +kernel
theorem tile_50_2 : tile 50 2 = true := by decide +kernel
theorem tile_50_3 : tile 50 3 = true := by decide +kernel
theorem tile_50_4 : tile 50 4 = true := by decide +kernel
theorem tile_50_5 : tile 50 5 = true := by decide +kernel
theorem tile_50_6 : tile 50 6 = true := by decide +kernel
theorem tile_50_7 : tile 50 7 = true := by decide +kernel
theorem tile_50_8 : tile 50 8 = true := by decide +kernel
theorem tile_50_9 : tile 50 9 = true := by decide +kernel
theorem tile_50_10 : tile 50 10 = true := by decide +kernel
theorem tile_50_11 : tile 50 11 = true := by decide +kernel
theorem tile_50_12 : tile 50 12 = true := by decide +kernel
theorem tile_50_13 : tile 50 13 = true := by decide +kernel
theorem tile_50_14 : tile 50 14 = true := by decide +kernel
theorem tile_50_15 : tile 50 15 = true := by decide +kernel

lemma quarter_50_0 : ∀ j < 4, tile 50 (0+j) = true :=
  four (tile 50) 0 tile_50_0 tile_50_1 tile_50_2 tile_50_3

lemma quarter_50_1 : ∀ j < 4, tile 50 (4+j) = true :=
  four (tile 50) 4 tile_50_4 tile_50_5 tile_50_6 tile_50_7

lemma quarter_50_2 : ∀ j < 4, tile 50 (8+j) = true :=
  four (tile 50) 8 tile_50_8 tile_50_9 tile_50_10 tile_50_11

lemma quarter_50_3 : ∀ j < 4, tile 50 (12+j) = true :=
  four (tile 50) 12 tile_50_12 tile_50_13 tile_50_14 tile_50_15

theorem row_50 : Row 50 :=
  sixteen (tile 50) quarter_50_0 quarter_50_1 quarter_50_2 quarter_50_3

theorem tile_51_0 : tile 51 0 = true := by decide +kernel
theorem tile_51_1 : tile 51 1 = true := by decide +kernel
theorem tile_51_2 : tile 51 2 = true := by decide +kernel
theorem tile_51_3 : tile 51 3 = true := by decide +kernel
theorem tile_51_4 : tile 51 4 = true := by decide +kernel
theorem tile_51_5 : tile 51 5 = true := by decide +kernel
theorem tile_51_6 : tile 51 6 = true := by decide +kernel
theorem tile_51_7 : tile 51 7 = true := by decide +kernel
theorem tile_51_8 : tile 51 8 = true := by decide +kernel
theorem tile_51_9 : tile 51 9 = true := by decide +kernel
theorem tile_51_10 : tile 51 10 = true := by decide +kernel
theorem tile_51_11 : tile 51 11 = true := by decide +kernel
theorem tile_51_12 : tile 51 12 = true := by decide +kernel
theorem tile_51_13 : tile 51 13 = true := by decide +kernel
theorem tile_51_14 : tile 51 14 = true := by decide +kernel
theorem tile_51_15 : tile 51 15 = true := by decide +kernel

lemma quarter_51_0 : ∀ j < 4, tile 51 (0+j) = true :=
  four (tile 51) 0 tile_51_0 tile_51_1 tile_51_2 tile_51_3

lemma quarter_51_1 : ∀ j < 4, tile 51 (4+j) = true :=
  four (tile 51) 4 tile_51_4 tile_51_5 tile_51_6 tile_51_7

lemma quarter_51_2 : ∀ j < 4, tile 51 (8+j) = true :=
  four (tile 51) 8 tile_51_8 tile_51_9 tile_51_10 tile_51_11

lemma quarter_51_3 : ∀ j < 4, tile 51 (12+j) = true :=
  four (tile 51) 12 tile_51_12 tile_51_13 tile_51_14 tile_51_15

theorem row_51 : Row 51 :=
  sixteen (tile 51) quarter_51_0 quarter_51_1 quarter_51_2 quarter_51_3

end PachSelection.Orthant.Star
