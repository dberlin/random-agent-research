module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_92_0 : tile 92 0 = true := by decide +kernel
theorem tile_92_1 : tile 92 1 = true := by decide +kernel
theorem tile_92_2 : tile 92 2 = true := by decide +kernel
theorem tile_92_3 : tile 92 3 = true := by decide +kernel
theorem tile_92_4 : tile 92 4 = true := by decide +kernel
theorem tile_92_5 : tile 92 5 = true := by decide +kernel
theorem tile_92_6 : tile 92 6 = true := by decide +kernel
theorem tile_92_7 : tile 92 7 = true := by decide +kernel
theorem tile_92_8 : tile 92 8 = true := by decide +kernel
theorem tile_92_9 : tile 92 9 = true := by decide +kernel
theorem tile_92_10 : tile 92 10 = true := by decide +kernel
theorem tile_92_11 : tile 92 11 = true := by decide +kernel
theorem tile_92_12 : tile 92 12 = true := by decide +kernel
theorem tile_92_13 : tile 92 13 = true := by decide +kernel
theorem tile_92_14 : tile 92 14 = true := by decide +kernel
theorem tile_92_15 : tile 92 15 = true := by decide +kernel

lemma quarter_92_0 : ∀ j < 4, tile 92 (0+j) = true :=
  four (tile 92) 0 tile_92_0 tile_92_1 tile_92_2 tile_92_3

lemma quarter_92_1 : ∀ j < 4, tile 92 (4+j) = true :=
  four (tile 92) 4 tile_92_4 tile_92_5 tile_92_6 tile_92_7

lemma quarter_92_2 : ∀ j < 4, tile 92 (8+j) = true :=
  four (tile 92) 8 tile_92_8 tile_92_9 tile_92_10 tile_92_11

lemma quarter_92_3 : ∀ j < 4, tile 92 (12+j) = true :=
  four (tile 92) 12 tile_92_12 tile_92_13 tile_92_14 tile_92_15

theorem row_92 : Row 92 :=
  sixteen (tile 92) quarter_92_0 quarter_92_1 quarter_92_2 quarter_92_3

theorem tile_93_0 : tile 93 0 = true := by decide +kernel
theorem tile_93_1 : tile 93 1 = true := by decide +kernel
theorem tile_93_2 : tile 93 2 = true := by decide +kernel
theorem tile_93_3 : tile 93 3 = true := by decide +kernel
theorem tile_93_4 : tile 93 4 = true := by decide +kernel
theorem tile_93_5 : tile 93 5 = true := by decide +kernel
theorem tile_93_6 : tile 93 6 = true := by decide +kernel
theorem tile_93_7 : tile 93 7 = true := by decide +kernel
theorem tile_93_8 : tile 93 8 = true := by decide +kernel
theorem tile_93_9 : tile 93 9 = true := by decide +kernel
theorem tile_93_10 : tile 93 10 = true := by decide +kernel
theorem tile_93_11 : tile 93 11 = true := by decide +kernel
theorem tile_93_12 : tile 93 12 = true := by decide +kernel
theorem tile_93_13 : tile 93 13 = true := by decide +kernel
theorem tile_93_14 : tile 93 14 = true := by decide +kernel
theorem tile_93_15 : tile 93 15 = true := by decide +kernel

lemma quarter_93_0 : ∀ j < 4, tile 93 (0+j) = true :=
  four (tile 93) 0 tile_93_0 tile_93_1 tile_93_2 tile_93_3

lemma quarter_93_1 : ∀ j < 4, tile 93 (4+j) = true :=
  four (tile 93) 4 tile_93_4 tile_93_5 tile_93_6 tile_93_7

lemma quarter_93_2 : ∀ j < 4, tile 93 (8+j) = true :=
  four (tile 93) 8 tile_93_8 tile_93_9 tile_93_10 tile_93_11

lemma quarter_93_3 : ∀ j < 4, tile 93 (12+j) = true :=
  four (tile 93) 12 tile_93_12 tile_93_13 tile_93_14 tile_93_15

theorem row_93 : Row 93 :=
  sixteen (tile 93) quarter_93_0 quarter_93_1 quarter_93_2 quarter_93_3

end PachSelection.Orthant.Star
