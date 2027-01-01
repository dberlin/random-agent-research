module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_42_0 : tile 42 0 = true := by decide +kernel
theorem tile_42_1 : tile 42 1 = true := by decide +kernel
theorem tile_42_2 : tile 42 2 = true := by decide +kernel
theorem tile_42_3 : tile 42 3 = true := by decide +kernel
theorem tile_42_4 : tile 42 4 = true := by decide +kernel
theorem tile_42_5 : tile 42 5 = true := by decide +kernel
theorem tile_42_6 : tile 42 6 = true := by decide +kernel
theorem tile_42_7 : tile 42 7 = true := by decide +kernel
theorem tile_42_8 : tile 42 8 = true := by decide +kernel
theorem tile_42_9 : tile 42 9 = true := by decide +kernel
theorem tile_42_10 : tile 42 10 = true := by decide +kernel
theorem tile_42_11 : tile 42 11 = true := by decide +kernel
theorem tile_42_12 : tile 42 12 = true := by decide +kernel
theorem tile_42_13 : tile 42 13 = true := by decide +kernel
theorem tile_42_14 : tile 42 14 = true := by decide +kernel
theorem tile_42_15 : tile 42 15 = true := by decide +kernel

lemma quarter_42_0 : ∀ j < 4, tile 42 (0+j) = true :=
  four (tile 42) 0 tile_42_0 tile_42_1 tile_42_2 tile_42_3

lemma quarter_42_1 : ∀ j < 4, tile 42 (4+j) = true :=
  four (tile 42) 4 tile_42_4 tile_42_5 tile_42_6 tile_42_7

lemma quarter_42_2 : ∀ j < 4, tile 42 (8+j) = true :=
  four (tile 42) 8 tile_42_8 tile_42_9 tile_42_10 tile_42_11

lemma quarter_42_3 : ∀ j < 4, tile 42 (12+j) = true :=
  four (tile 42) 12 tile_42_12 tile_42_13 tile_42_14 tile_42_15

theorem row_42 : Row 42 :=
  sixteen (tile 42) quarter_42_0 quarter_42_1 quarter_42_2 quarter_42_3

theorem tile_43_0 : tile 43 0 = true := by decide +kernel
theorem tile_43_1 : tile 43 1 = true := by decide +kernel
theorem tile_43_2 : tile 43 2 = true := by decide +kernel
theorem tile_43_3 : tile 43 3 = true := by decide +kernel
theorem tile_43_4 : tile 43 4 = true := by decide +kernel
theorem tile_43_5 : tile 43 5 = true := by decide +kernel
theorem tile_43_6 : tile 43 6 = true := by decide +kernel
theorem tile_43_7 : tile 43 7 = true := by decide +kernel
theorem tile_43_8 : tile 43 8 = true := by decide +kernel
theorem tile_43_9 : tile 43 9 = true := by decide +kernel
theorem tile_43_10 : tile 43 10 = true := by decide +kernel
theorem tile_43_11 : tile 43 11 = true := by decide +kernel
theorem tile_43_12 : tile 43 12 = true := by decide +kernel
theorem tile_43_13 : tile 43 13 = true := by decide +kernel
theorem tile_43_14 : tile 43 14 = true := by decide +kernel
theorem tile_43_15 : tile 43 15 = true := by decide +kernel

lemma quarter_43_0 : ∀ j < 4, tile 43 (0+j) = true :=
  four (tile 43) 0 tile_43_0 tile_43_1 tile_43_2 tile_43_3

lemma quarter_43_1 : ∀ j < 4, tile 43 (4+j) = true :=
  four (tile 43) 4 tile_43_4 tile_43_5 tile_43_6 tile_43_7

lemma quarter_43_2 : ∀ j < 4, tile 43 (8+j) = true :=
  four (tile 43) 8 tile_43_8 tile_43_9 tile_43_10 tile_43_11

lemma quarter_43_3 : ∀ j < 4, tile 43 (12+j) = true :=
  four (tile 43) 12 tile_43_12 tile_43_13 tile_43_14 tile_43_15

theorem row_43 : Row 43 :=
  sixteen (tile 43) quarter_43_0 quarter_43_1 quarter_43_2 quarter_43_3

end PachSelection.Orthant.Star
