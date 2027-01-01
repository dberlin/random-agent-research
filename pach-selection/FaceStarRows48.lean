module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_48_0 : tile 48 0 = true := by decide +kernel
theorem tile_48_1 : tile 48 1 = true := by decide +kernel
theorem tile_48_2 : tile 48 2 = true := by decide +kernel
theorem tile_48_3 : tile 48 3 = true := by decide +kernel
theorem tile_48_4 : tile 48 4 = true := by decide +kernel
theorem tile_48_5 : tile 48 5 = true := by decide +kernel
theorem tile_48_6 : tile 48 6 = true := by decide +kernel
theorem tile_48_7 : tile 48 7 = true := by decide +kernel
theorem tile_48_8 : tile 48 8 = true := by decide +kernel
theorem tile_48_9 : tile 48 9 = true := by decide +kernel
theorem tile_48_10 : tile 48 10 = true := by decide +kernel
theorem tile_48_11 : tile 48 11 = true := by decide +kernel
theorem tile_48_12 : tile 48 12 = true := by decide +kernel
theorem tile_48_13 : tile 48 13 = true := by decide +kernel
theorem tile_48_14 : tile 48 14 = true := by decide +kernel
theorem tile_48_15 : tile 48 15 = true := by decide +kernel

lemma quarter_48_0 : ∀ j < 4, tile 48 (0+j) = true :=
  four (tile 48) 0 tile_48_0 tile_48_1 tile_48_2 tile_48_3

lemma quarter_48_1 : ∀ j < 4, tile 48 (4+j) = true :=
  four (tile 48) 4 tile_48_4 tile_48_5 tile_48_6 tile_48_7

lemma quarter_48_2 : ∀ j < 4, tile 48 (8+j) = true :=
  four (tile 48) 8 tile_48_8 tile_48_9 tile_48_10 tile_48_11

lemma quarter_48_3 : ∀ j < 4, tile 48 (12+j) = true :=
  four (tile 48) 12 tile_48_12 tile_48_13 tile_48_14 tile_48_15

theorem row_48 : Row 48 :=
  sixteen (tile 48) quarter_48_0 quarter_48_1 quarter_48_2 quarter_48_3

theorem tile_49_0 : tile 49 0 = true := by decide +kernel
theorem tile_49_1 : tile 49 1 = true := by decide +kernel
theorem tile_49_2 : tile 49 2 = true := by decide +kernel
theorem tile_49_3 : tile 49 3 = true := by decide +kernel
theorem tile_49_4 : tile 49 4 = true := by decide +kernel
theorem tile_49_5 : tile 49 5 = true := by decide +kernel
theorem tile_49_6 : tile 49 6 = true := by decide +kernel
theorem tile_49_7 : tile 49 7 = true := by decide +kernel
theorem tile_49_8 : tile 49 8 = true := by decide +kernel
theorem tile_49_9 : tile 49 9 = true := by decide +kernel
theorem tile_49_10 : tile 49 10 = true := by decide +kernel
theorem tile_49_11 : tile 49 11 = true := by decide +kernel
theorem tile_49_12 : tile 49 12 = true := by decide +kernel
theorem tile_49_13 : tile 49 13 = true := by decide +kernel
theorem tile_49_14 : tile 49 14 = true := by decide +kernel
theorem tile_49_15 : tile 49 15 = true := by decide +kernel

lemma quarter_49_0 : ∀ j < 4, tile 49 (0+j) = true :=
  four (tile 49) 0 tile_49_0 tile_49_1 tile_49_2 tile_49_3

lemma quarter_49_1 : ∀ j < 4, tile 49 (4+j) = true :=
  four (tile 49) 4 tile_49_4 tile_49_5 tile_49_6 tile_49_7

lemma quarter_49_2 : ∀ j < 4, tile 49 (8+j) = true :=
  four (tile 49) 8 tile_49_8 tile_49_9 tile_49_10 tile_49_11

lemma quarter_49_3 : ∀ j < 4, tile 49 (12+j) = true :=
  four (tile 49) 12 tile_49_12 tile_49_13 tile_49_14 tile_49_15

theorem row_49 : Row 49 :=
  sixteen (tile 49) quarter_49_0 quarter_49_1 quarter_49_2 quarter_49_3

end PachSelection.Orthant.Star
