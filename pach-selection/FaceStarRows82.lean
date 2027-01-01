module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_82_0 : tile 82 0 = true := by decide +kernel
theorem tile_82_1 : tile 82 1 = true := by decide +kernel
theorem tile_82_2 : tile 82 2 = true := by decide +kernel
theorem tile_82_3 : tile 82 3 = true := by decide +kernel
theorem tile_82_4 : tile 82 4 = true := by decide +kernel
theorem tile_82_5 : tile 82 5 = true := by decide +kernel
theorem tile_82_6 : tile 82 6 = true := by decide +kernel
theorem tile_82_7 : tile 82 7 = true := by decide +kernel
theorem tile_82_8 : tile 82 8 = true := by decide +kernel
theorem tile_82_9 : tile 82 9 = true := by decide +kernel
theorem tile_82_10 : tile 82 10 = true := by decide +kernel
theorem tile_82_11 : tile 82 11 = true := by decide +kernel
theorem tile_82_12 : tile 82 12 = true := by decide +kernel
theorem tile_82_13 : tile 82 13 = true := by decide +kernel
theorem tile_82_14 : tile 82 14 = true := by decide +kernel
theorem tile_82_15 : tile 82 15 = true := by decide +kernel

lemma quarter_82_0 : ∀ j < 4, tile 82 (0+j) = true :=
  four (tile 82) 0 tile_82_0 tile_82_1 tile_82_2 tile_82_3

lemma quarter_82_1 : ∀ j < 4, tile 82 (4+j) = true :=
  four (tile 82) 4 tile_82_4 tile_82_5 tile_82_6 tile_82_7

lemma quarter_82_2 : ∀ j < 4, tile 82 (8+j) = true :=
  four (tile 82) 8 tile_82_8 tile_82_9 tile_82_10 tile_82_11

lemma quarter_82_3 : ∀ j < 4, tile 82 (12+j) = true :=
  four (tile 82) 12 tile_82_12 tile_82_13 tile_82_14 tile_82_15

theorem row_82 : Row 82 :=
  sixteen (tile 82) quarter_82_0 quarter_82_1 quarter_82_2 quarter_82_3

theorem tile_83_0 : tile 83 0 = true := by decide +kernel
theorem tile_83_1 : tile 83 1 = true := by decide +kernel
theorem tile_83_2 : tile 83 2 = true := by decide +kernel
theorem tile_83_3 : tile 83 3 = true := by decide +kernel
theorem tile_83_4 : tile 83 4 = true := by decide +kernel
theorem tile_83_5 : tile 83 5 = true := by decide +kernel
theorem tile_83_6 : tile 83 6 = true := by decide +kernel
theorem tile_83_7 : tile 83 7 = true := by decide +kernel
theorem tile_83_8 : tile 83 8 = true := by decide +kernel
theorem tile_83_9 : tile 83 9 = true := by decide +kernel
theorem tile_83_10 : tile 83 10 = true := by decide +kernel
theorem tile_83_11 : tile 83 11 = true := by decide +kernel
theorem tile_83_12 : tile 83 12 = true := by decide +kernel
theorem tile_83_13 : tile 83 13 = true := by decide +kernel
theorem tile_83_14 : tile 83 14 = true := by decide +kernel
theorem tile_83_15 : tile 83 15 = true := by decide +kernel

lemma quarter_83_0 : ∀ j < 4, tile 83 (0+j) = true :=
  four (tile 83) 0 tile_83_0 tile_83_1 tile_83_2 tile_83_3

lemma quarter_83_1 : ∀ j < 4, tile 83 (4+j) = true :=
  four (tile 83) 4 tile_83_4 tile_83_5 tile_83_6 tile_83_7

lemma quarter_83_2 : ∀ j < 4, tile 83 (8+j) = true :=
  four (tile 83) 8 tile_83_8 tile_83_9 tile_83_10 tile_83_11

lemma quarter_83_3 : ∀ j < 4, tile 83 (12+j) = true :=
  four (tile 83) 12 tile_83_12 tile_83_13 tile_83_14 tile_83_15

theorem row_83 : Row 83 :=
  sixteen (tile 83) quarter_83_0 quarter_83_1 quarter_83_2 quarter_83_3

end PachSelection.Orthant.Star
