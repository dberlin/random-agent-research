module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_56_0 : tile 56 0 = true := by decide +kernel
theorem tile_56_1 : tile 56 1 = true := by decide +kernel
theorem tile_56_2 : tile 56 2 = true := by decide +kernel
theorem tile_56_3 : tile 56 3 = true := by decide +kernel
theorem tile_56_4 : tile 56 4 = true := by decide +kernel
theorem tile_56_5 : tile 56 5 = true := by decide +kernel
theorem tile_56_6 : tile 56 6 = true := by decide +kernel
theorem tile_56_7 : tile 56 7 = true := by decide +kernel
theorem tile_56_8 : tile 56 8 = true := by decide +kernel
theorem tile_56_9 : tile 56 9 = true := by decide +kernel
theorem tile_56_10 : tile 56 10 = true := by decide +kernel
theorem tile_56_11 : tile 56 11 = true := by decide +kernel
theorem tile_56_12 : tile 56 12 = true := by decide +kernel
theorem tile_56_13 : tile 56 13 = true := by decide +kernel
theorem tile_56_14 : tile 56 14 = true := by decide +kernel
theorem tile_56_15 : tile 56 15 = true := by decide +kernel

lemma quarter_56_0 : ∀ j < 4, tile 56 (0+j) = true :=
  four (tile 56) 0 tile_56_0 tile_56_1 tile_56_2 tile_56_3

lemma quarter_56_1 : ∀ j < 4, tile 56 (4+j) = true :=
  four (tile 56) 4 tile_56_4 tile_56_5 tile_56_6 tile_56_7

lemma quarter_56_2 : ∀ j < 4, tile 56 (8+j) = true :=
  four (tile 56) 8 tile_56_8 tile_56_9 tile_56_10 tile_56_11

lemma quarter_56_3 : ∀ j < 4, tile 56 (12+j) = true :=
  four (tile 56) 12 tile_56_12 tile_56_13 tile_56_14 tile_56_15

theorem row_56 : Row 56 :=
  sixteen (tile 56) quarter_56_0 quarter_56_1 quarter_56_2 quarter_56_3

theorem tile_57_0 : tile 57 0 = true := by decide +kernel
theorem tile_57_1 : tile 57 1 = true := by decide +kernel
theorem tile_57_2 : tile 57 2 = true := by decide +kernel
theorem tile_57_3 : tile 57 3 = true := by decide +kernel
theorem tile_57_4 : tile 57 4 = true := by decide +kernel
theorem tile_57_5 : tile 57 5 = true := by decide +kernel
theorem tile_57_6 : tile 57 6 = true := by decide +kernel
theorem tile_57_7 : tile 57 7 = true := by decide +kernel
theorem tile_57_8 : tile 57 8 = true := by decide +kernel
theorem tile_57_9 : tile 57 9 = true := by decide +kernel
theorem tile_57_10 : tile 57 10 = true := by decide +kernel
theorem tile_57_11 : tile 57 11 = true := by decide +kernel
theorem tile_57_12 : tile 57 12 = true := by decide +kernel
theorem tile_57_13 : tile 57 13 = true := by decide +kernel
theorem tile_57_14 : tile 57 14 = true := by decide +kernel
theorem tile_57_15 : tile 57 15 = true := by decide +kernel

lemma quarter_57_0 : ∀ j < 4, tile 57 (0+j) = true :=
  four (tile 57) 0 tile_57_0 tile_57_1 tile_57_2 tile_57_3

lemma quarter_57_1 : ∀ j < 4, tile 57 (4+j) = true :=
  four (tile 57) 4 tile_57_4 tile_57_5 tile_57_6 tile_57_7

lemma quarter_57_2 : ∀ j < 4, tile 57 (8+j) = true :=
  four (tile 57) 8 tile_57_8 tile_57_9 tile_57_10 tile_57_11

lemma quarter_57_3 : ∀ j < 4, tile 57 (12+j) = true :=
  four (tile 57) 12 tile_57_12 tile_57_13 tile_57_14 tile_57_15

theorem row_57 : Row 57 :=
  sixteen (tile 57) quarter_57_0 quarter_57_1 quarter_57_2 quarter_57_3

end PachSelection.Orthant.Star
