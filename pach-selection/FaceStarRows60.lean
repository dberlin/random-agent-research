module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_60_0 : tile 60 0 = true := by decide +kernel
theorem tile_60_1 : tile 60 1 = true := by decide +kernel
theorem tile_60_2 : tile 60 2 = true := by decide +kernel
theorem tile_60_3 : tile 60 3 = true := by decide +kernel
theorem tile_60_4 : tile 60 4 = true := by decide +kernel
theorem tile_60_5 : tile 60 5 = true := by decide +kernel
theorem tile_60_6 : tile 60 6 = true := by decide +kernel
theorem tile_60_7 : tile 60 7 = true := by decide +kernel
theorem tile_60_8 : tile 60 8 = true := by decide +kernel
theorem tile_60_9 : tile 60 9 = true := by decide +kernel
theorem tile_60_10 : tile 60 10 = true := by decide +kernel
theorem tile_60_11 : tile 60 11 = true := by decide +kernel
theorem tile_60_12 : tile 60 12 = true := by decide +kernel
theorem tile_60_13 : tile 60 13 = true := by decide +kernel
theorem tile_60_14 : tile 60 14 = true := by decide +kernel
theorem tile_60_15 : tile 60 15 = true := by decide +kernel

lemma quarter_60_0 : ∀ j < 4, tile 60 (0+j) = true :=
  four (tile 60) 0 tile_60_0 tile_60_1 tile_60_2 tile_60_3

lemma quarter_60_1 : ∀ j < 4, tile 60 (4+j) = true :=
  four (tile 60) 4 tile_60_4 tile_60_5 tile_60_6 tile_60_7

lemma quarter_60_2 : ∀ j < 4, tile 60 (8+j) = true :=
  four (tile 60) 8 tile_60_8 tile_60_9 tile_60_10 tile_60_11

lemma quarter_60_3 : ∀ j < 4, tile 60 (12+j) = true :=
  four (tile 60) 12 tile_60_12 tile_60_13 tile_60_14 tile_60_15

theorem row_60 : Row 60 :=
  sixteen (tile 60) quarter_60_0 quarter_60_1 quarter_60_2 quarter_60_3

theorem tile_61_0 : tile 61 0 = true := by decide +kernel
theorem tile_61_1 : tile 61 1 = true := by decide +kernel
theorem tile_61_2 : tile 61 2 = true := by decide +kernel
theorem tile_61_3 : tile 61 3 = true := by decide +kernel
theorem tile_61_4 : tile 61 4 = true := by decide +kernel
theorem tile_61_5 : tile 61 5 = true := by decide +kernel
theorem tile_61_6 : tile 61 6 = true := by decide +kernel
theorem tile_61_7 : tile 61 7 = true := by decide +kernel
theorem tile_61_8 : tile 61 8 = true := by decide +kernel
theorem tile_61_9 : tile 61 9 = true := by decide +kernel
theorem tile_61_10 : tile 61 10 = true := by decide +kernel
theorem tile_61_11 : tile 61 11 = true := by decide +kernel
theorem tile_61_12 : tile 61 12 = true := by decide +kernel
theorem tile_61_13 : tile 61 13 = true := by decide +kernel
theorem tile_61_14 : tile 61 14 = true := by decide +kernel
theorem tile_61_15 : tile 61 15 = true := by decide +kernel

lemma quarter_61_0 : ∀ j < 4, tile 61 (0+j) = true :=
  four (tile 61) 0 tile_61_0 tile_61_1 tile_61_2 tile_61_3

lemma quarter_61_1 : ∀ j < 4, tile 61 (4+j) = true :=
  four (tile 61) 4 tile_61_4 tile_61_5 tile_61_6 tile_61_7

lemma quarter_61_2 : ∀ j < 4, tile 61 (8+j) = true :=
  four (tile 61) 8 tile_61_8 tile_61_9 tile_61_10 tile_61_11

lemma quarter_61_3 : ∀ j < 4, tile 61 (12+j) = true :=
  four (tile 61) 12 tile_61_12 tile_61_13 tile_61_14 tile_61_15

theorem row_61 : Row 61 :=
  sixteen (tile 61) quarter_61_0 quarter_61_1 quarter_61_2 quarter_61_3

end PachSelection.Orthant.Star
