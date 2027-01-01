module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_66_0 : tile 66 0 = true := by decide +kernel
theorem tile_66_1 : tile 66 1 = true := by decide +kernel
theorem tile_66_2 : tile 66 2 = true := by decide +kernel
theorem tile_66_3 : tile 66 3 = true := by decide +kernel
theorem tile_66_4 : tile 66 4 = true := by decide +kernel
theorem tile_66_5 : tile 66 5 = true := by decide +kernel
theorem tile_66_6 : tile 66 6 = true := by decide +kernel
theorem tile_66_7 : tile 66 7 = true := by decide +kernel
theorem tile_66_8 : tile 66 8 = true := by decide +kernel
theorem tile_66_9 : tile 66 9 = true := by decide +kernel
theorem tile_66_10 : tile 66 10 = true := by decide +kernel
theorem tile_66_11 : tile 66 11 = true := by decide +kernel
theorem tile_66_12 : tile 66 12 = true := by decide +kernel
theorem tile_66_13 : tile 66 13 = true := by decide +kernel
theorem tile_66_14 : tile 66 14 = true := by decide +kernel
theorem tile_66_15 : tile 66 15 = true := by decide +kernel

lemma quarter_66_0 : ∀ j < 4, tile 66 (0+j) = true :=
  four (tile 66) 0 tile_66_0 tile_66_1 tile_66_2 tile_66_3

lemma quarter_66_1 : ∀ j < 4, tile 66 (4+j) = true :=
  four (tile 66) 4 tile_66_4 tile_66_5 tile_66_6 tile_66_7

lemma quarter_66_2 : ∀ j < 4, tile 66 (8+j) = true :=
  four (tile 66) 8 tile_66_8 tile_66_9 tile_66_10 tile_66_11

lemma quarter_66_3 : ∀ j < 4, tile 66 (12+j) = true :=
  four (tile 66) 12 tile_66_12 tile_66_13 tile_66_14 tile_66_15

theorem row_66 : Row 66 :=
  sixteen (tile 66) quarter_66_0 quarter_66_1 quarter_66_2 quarter_66_3

theorem tile_67_0 : tile 67 0 = true := by decide +kernel
theorem tile_67_1 : tile 67 1 = true := by decide +kernel
theorem tile_67_2 : tile 67 2 = true := by decide +kernel
theorem tile_67_3 : tile 67 3 = true := by decide +kernel
theorem tile_67_4 : tile 67 4 = true := by decide +kernel
theorem tile_67_5 : tile 67 5 = true := by decide +kernel
theorem tile_67_6 : tile 67 6 = true := by decide +kernel
theorem tile_67_7 : tile 67 7 = true := by decide +kernel
theorem tile_67_8 : tile 67 8 = true := by decide +kernel
theorem tile_67_9 : tile 67 9 = true := by decide +kernel
theorem tile_67_10 : tile 67 10 = true := by decide +kernel
theorem tile_67_11 : tile 67 11 = true := by decide +kernel
theorem tile_67_12 : tile 67 12 = true := by decide +kernel
theorem tile_67_13 : tile 67 13 = true := by decide +kernel
theorem tile_67_14 : tile 67 14 = true := by decide +kernel
theorem tile_67_15 : tile 67 15 = true := by decide +kernel

lemma quarter_67_0 : ∀ j < 4, tile 67 (0+j) = true :=
  four (tile 67) 0 tile_67_0 tile_67_1 tile_67_2 tile_67_3

lemma quarter_67_1 : ∀ j < 4, tile 67 (4+j) = true :=
  four (tile 67) 4 tile_67_4 tile_67_5 tile_67_6 tile_67_7

lemma quarter_67_2 : ∀ j < 4, tile 67 (8+j) = true :=
  four (tile 67) 8 tile_67_8 tile_67_9 tile_67_10 tile_67_11

lemma quarter_67_3 : ∀ j < 4, tile 67 (12+j) = true :=
  four (tile 67) 12 tile_67_12 tile_67_13 tile_67_14 tile_67_15

theorem row_67 : Row 67 :=
  sixteen (tile 67) quarter_67_0 quarter_67_1 quarter_67_2 quarter_67_3

end PachSelection.Orthant.Star
