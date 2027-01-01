module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_94_0 : tile 94 0 = true := by decide +kernel
theorem tile_94_1 : tile 94 1 = true := by decide +kernel
theorem tile_94_2 : tile 94 2 = true := by decide +kernel
theorem tile_94_3 : tile 94 3 = true := by decide +kernel
theorem tile_94_4 : tile 94 4 = true := by decide +kernel
theorem tile_94_5 : tile 94 5 = true := by decide +kernel
theorem tile_94_6 : tile 94 6 = true := by decide +kernel
theorem tile_94_7 : tile 94 7 = true := by decide +kernel
theorem tile_94_8 : tile 94 8 = true := by decide +kernel
theorem tile_94_9 : tile 94 9 = true := by decide +kernel
theorem tile_94_10 : tile 94 10 = true := by decide +kernel
theorem tile_94_11 : tile 94 11 = true := by decide +kernel
theorem tile_94_12 : tile 94 12 = true := by decide +kernel
theorem tile_94_13 : tile 94 13 = true := by decide +kernel
theorem tile_94_14 : tile 94 14 = true := by decide +kernel
theorem tile_94_15 : tile 94 15 = true := by decide +kernel

lemma quarter_94_0 : ∀ j < 4, tile 94 (0+j) = true :=
  four (tile 94) 0 tile_94_0 tile_94_1 tile_94_2 tile_94_3

lemma quarter_94_1 : ∀ j < 4, tile 94 (4+j) = true :=
  four (tile 94) 4 tile_94_4 tile_94_5 tile_94_6 tile_94_7

lemma quarter_94_2 : ∀ j < 4, tile 94 (8+j) = true :=
  four (tile 94) 8 tile_94_8 tile_94_9 tile_94_10 tile_94_11

lemma quarter_94_3 : ∀ j < 4, tile 94 (12+j) = true :=
  four (tile 94) 12 tile_94_12 tile_94_13 tile_94_14 tile_94_15

theorem row_94 : Row 94 :=
  sixteen (tile 94) quarter_94_0 quarter_94_1 quarter_94_2 quarter_94_3

theorem tile_95_0 : tile 95 0 = true := by decide +kernel
theorem tile_95_1 : tile 95 1 = true := by decide +kernel
theorem tile_95_2 : tile 95 2 = true := by decide +kernel
theorem tile_95_3 : tile 95 3 = true := by decide +kernel
theorem tile_95_4 : tile 95 4 = true := by decide +kernel
theorem tile_95_5 : tile 95 5 = true := by decide +kernel
theorem tile_95_6 : tile 95 6 = true := by decide +kernel
theorem tile_95_7 : tile 95 7 = true := by decide +kernel
theorem tile_95_8 : tile 95 8 = true := by decide +kernel
theorem tile_95_9 : tile 95 9 = true := by decide +kernel
theorem tile_95_10 : tile 95 10 = true := by decide +kernel
theorem tile_95_11 : tile 95 11 = true := by decide +kernel
theorem tile_95_12 : tile 95 12 = true := by decide +kernel
theorem tile_95_13 : tile 95 13 = true := by decide +kernel
theorem tile_95_14 : tile 95 14 = true := by decide +kernel
theorem tile_95_15 : tile 95 15 = true := by decide +kernel

lemma quarter_95_0 : ∀ j < 4, tile 95 (0+j) = true :=
  four (tile 95) 0 tile_95_0 tile_95_1 tile_95_2 tile_95_3

lemma quarter_95_1 : ∀ j < 4, tile 95 (4+j) = true :=
  four (tile 95) 4 tile_95_4 tile_95_5 tile_95_6 tile_95_7

lemma quarter_95_2 : ∀ j < 4, tile 95 (8+j) = true :=
  four (tile 95) 8 tile_95_8 tile_95_9 tile_95_10 tile_95_11

lemma quarter_95_3 : ∀ j < 4, tile 95 (12+j) = true :=
  four (tile 95) 12 tile_95_12 tile_95_13 tile_95_14 tile_95_15

theorem row_95 : Row 95 :=
  sixteen (tile 95) quarter_95_0 quarter_95_1 quarter_95_2 quarter_95_3

end PachSelection.Orthant.Star
