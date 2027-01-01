module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_80_0 : tile 80 0 = true := by decide +kernel
theorem tile_80_1 : tile 80 1 = true := by decide +kernel
theorem tile_80_2 : tile 80 2 = true := by decide +kernel
theorem tile_80_3 : tile 80 3 = true := by decide +kernel
theorem tile_80_4 : tile 80 4 = true := by decide +kernel
theorem tile_80_5 : tile 80 5 = true := by decide +kernel
theorem tile_80_6 : tile 80 6 = true := by decide +kernel
theorem tile_80_7 : tile 80 7 = true := by decide +kernel
theorem tile_80_8 : tile 80 8 = true := by decide +kernel
theorem tile_80_9 : tile 80 9 = true := by decide +kernel
theorem tile_80_10 : tile 80 10 = true := by decide +kernel
theorem tile_80_11 : tile 80 11 = true := by decide +kernel
theorem tile_80_12 : tile 80 12 = true := by decide +kernel
theorem tile_80_13 : tile 80 13 = true := by decide +kernel
theorem tile_80_14 : tile 80 14 = true := by decide +kernel
theorem tile_80_15 : tile 80 15 = true := by decide +kernel

lemma quarter_80_0 : ∀ j < 4, tile 80 (0+j) = true :=
  four (tile 80) 0 tile_80_0 tile_80_1 tile_80_2 tile_80_3

lemma quarter_80_1 : ∀ j < 4, tile 80 (4+j) = true :=
  four (tile 80) 4 tile_80_4 tile_80_5 tile_80_6 tile_80_7

lemma quarter_80_2 : ∀ j < 4, tile 80 (8+j) = true :=
  four (tile 80) 8 tile_80_8 tile_80_9 tile_80_10 tile_80_11

lemma quarter_80_3 : ∀ j < 4, tile 80 (12+j) = true :=
  four (tile 80) 12 tile_80_12 tile_80_13 tile_80_14 tile_80_15

theorem row_80 : Row 80 :=
  sixteen (tile 80) quarter_80_0 quarter_80_1 quarter_80_2 quarter_80_3

theorem tile_81_0 : tile 81 0 = true := by decide +kernel
theorem tile_81_1 : tile 81 1 = true := by decide +kernel
theorem tile_81_2 : tile 81 2 = true := by decide +kernel
theorem tile_81_3 : tile 81 3 = true := by decide +kernel
theorem tile_81_4 : tile 81 4 = true := by decide +kernel
theorem tile_81_5 : tile 81 5 = true := by decide +kernel
theorem tile_81_6 : tile 81 6 = true := by decide +kernel
theorem tile_81_7 : tile 81 7 = true := by decide +kernel
theorem tile_81_8 : tile 81 8 = true := by decide +kernel
theorem tile_81_9 : tile 81 9 = true := by decide +kernel
theorem tile_81_10 : tile 81 10 = true := by decide +kernel
theorem tile_81_11 : tile 81 11 = true := by decide +kernel
theorem tile_81_12 : tile 81 12 = true := by decide +kernel
theorem tile_81_13 : tile 81 13 = true := by decide +kernel
theorem tile_81_14 : tile 81 14 = true := by decide +kernel
theorem tile_81_15 : tile 81 15 = true := by decide +kernel

lemma quarter_81_0 : ∀ j < 4, tile 81 (0+j) = true :=
  four (tile 81) 0 tile_81_0 tile_81_1 tile_81_2 tile_81_3

lemma quarter_81_1 : ∀ j < 4, tile 81 (4+j) = true :=
  four (tile 81) 4 tile_81_4 tile_81_5 tile_81_6 tile_81_7

lemma quarter_81_2 : ∀ j < 4, tile 81 (8+j) = true :=
  four (tile 81) 8 tile_81_8 tile_81_9 tile_81_10 tile_81_11

lemma quarter_81_3 : ∀ j < 4, tile 81 (12+j) = true :=
  four (tile 81) 12 tile_81_12 tile_81_13 tile_81_14 tile_81_15

theorem row_81 : Row 81 :=
  sixteen (tile 81) quarter_81_0 quarter_81_1 quarter_81_2 quarter_81_3

end PachSelection.Orthant.Star
