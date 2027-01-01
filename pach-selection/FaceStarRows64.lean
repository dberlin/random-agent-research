module

public import FaceStarAssemble
public import FaceStarFirst

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_64_0 : tile 64 0 = true := by decide +kernel
theorem tile_64_1 : tile 64 1 = true := by decide +kernel
theorem tile_64_2 : tile 64 2 = true := by decide +kernel
theorem tile_64_3 : tile 64 3 = true := by decide +kernel
theorem tile_64_4 : tile 64 4 = true := by decide +kernel
theorem tile_64_5 : tile 64 5 = true := by decide +kernel
theorem tile_64_6 : tile 64 6 = true := by decide +kernel
theorem tile_64_7 : tile 64 7 = true := by decide +kernel
theorem tile_64_8 : tile 64 8 = true := by decide +kernel
theorem tile_64_9 : tile 64 9 = true := by decide +kernel
theorem tile_64_10 : tile 64 10 = true := by decide +kernel
theorem tile_64_11 : tile 64 11 = true := by decide +kernel
theorem tile_64_12 : tile 64 12 = true := by decide +kernel
theorem tile_64_13 : tile 64 13 = true := by decide +kernel
theorem tile_64_14 : tile 64 14 = true := by decide +kernel
theorem tile_64_15 : tile 64 15 = true := by decide +kernel

lemma quarter_64_0 : ∀ j < 4, tile 64 (0+j) = true :=
  four (tile 64) 0 tile_64_0 tile_64_1 tile_64_2 tile_64_3

lemma quarter_64_1 : ∀ j < 4, tile 64 (4+j) = true :=
  four (tile 64) 4 tile_64_4 tile_64_5 tile_64_6 tile_64_7

lemma quarter_64_2 : ∀ j < 4, tile 64 (8+j) = true :=
  four (tile 64) 8 tile_64_8 tile_64_9 tile_64_10 tile_64_11

lemma quarter_64_3 : ∀ j < 4, tile 64 (12+j) = true :=
  four (tile 64) 12 tile_64_12 tile_64_13 tile_64_14 tile_64_15

theorem row_64 : Row 64 :=
  sixteen (tile 64) quarter_64_0 quarter_64_1 quarter_64_2 quarter_64_3

theorem tile_65_1 : tile 65 1 = true := by decide +kernel
theorem tile_65_2 : tile 65 2 = true := by decide +kernel
theorem tile_65_3 : tile 65 3 = true := by decide +kernel
theorem tile_65_4 : tile 65 4 = true := by decide +kernel
theorem tile_65_5 : tile 65 5 = true := by decide +kernel
theorem tile_65_6 : tile 65 6 = true := by decide +kernel
theorem tile_65_7 : tile 65 7 = true := by decide +kernel
theorem tile_65_8 : tile 65 8 = true := by decide +kernel
theorem tile_65_9 : tile 65 9 = true := by decide +kernel
theorem tile_65_10 : tile 65 10 = true := by decide +kernel
theorem tile_65_11 : tile 65 11 = true := by decide +kernel
theorem tile_65_12 : tile 65 12 = true := by decide +kernel
theorem tile_65_13 : tile 65 13 = true := by decide +kernel
theorem tile_65_14 : tile 65 14 = true := by decide +kernel
theorem tile_65_15 : tile 65 15 = true := by decide +kernel

lemma quarter_65_0 : ∀ j < 4, tile 65 (0+j) = true :=
  four (tile 65) 0 tile_65_0 tile_65_1 tile_65_2 tile_65_3

lemma quarter_65_1 : ∀ j < 4, tile 65 (4+j) = true :=
  four (tile 65) 4 tile_65_4 tile_65_5 tile_65_6 tile_65_7

lemma quarter_65_2 : ∀ j < 4, tile 65 (8+j) = true :=
  four (tile 65) 8 tile_65_8 tile_65_9 tile_65_10 tile_65_11

lemma quarter_65_3 : ∀ j < 4, tile 65 (12+j) = true :=
  four (tile 65) 12 tile_65_12 tile_65_13 tile_65_14 tile_65_15

theorem row_65 : Row 65 :=
  sixteen (tile 65) quarter_65_0 quarter_65_1 quarter_65_2 quarter_65_3

end PachSelection.Orthant.Star
