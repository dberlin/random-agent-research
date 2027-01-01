module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_46_0 : tile 46 0 = true := by decide +kernel
theorem tile_46_1 : tile 46 1 = true := by decide +kernel
theorem tile_46_2 : tile 46 2 = true := by decide +kernel
theorem tile_46_3 : tile 46 3 = true := by decide +kernel
theorem tile_46_4 : tile 46 4 = true := by decide +kernel
theorem tile_46_5 : tile 46 5 = true := by decide +kernel
theorem tile_46_6 : tile 46 6 = true := by decide +kernel
theorem tile_46_7 : tile 46 7 = true := by decide +kernel
theorem tile_46_8 : tile 46 8 = true := by decide +kernel
theorem tile_46_9 : tile 46 9 = true := by decide +kernel
theorem tile_46_10 : tile 46 10 = true := by decide +kernel
theorem tile_46_11 : tile 46 11 = true := by decide +kernel
theorem tile_46_12 : tile 46 12 = true := by decide +kernel
theorem tile_46_13 : tile 46 13 = true := by decide +kernel
theorem tile_46_14 : tile 46 14 = true := by decide +kernel
theorem tile_46_15 : tile 46 15 = true := by decide +kernel

lemma quarter_46_0 : ∀ j < 4, tile 46 (0+j) = true :=
  four (tile 46) 0 tile_46_0 tile_46_1 tile_46_2 tile_46_3

lemma quarter_46_1 : ∀ j < 4, tile 46 (4+j) = true :=
  four (tile 46) 4 tile_46_4 tile_46_5 tile_46_6 tile_46_7

lemma quarter_46_2 : ∀ j < 4, tile 46 (8+j) = true :=
  four (tile 46) 8 tile_46_8 tile_46_9 tile_46_10 tile_46_11

lemma quarter_46_3 : ∀ j < 4, tile 46 (12+j) = true :=
  four (tile 46) 12 tile_46_12 tile_46_13 tile_46_14 tile_46_15

theorem row_46 : Row 46 :=
  sixteen (tile 46) quarter_46_0 quarter_46_1 quarter_46_2 quarter_46_3

theorem tile_47_0 : tile 47 0 = true := by decide +kernel
theorem tile_47_1 : tile 47 1 = true := by decide +kernel
theorem tile_47_2 : tile 47 2 = true := by decide +kernel
theorem tile_47_3 : tile 47 3 = true := by decide +kernel
theorem tile_47_4 : tile 47 4 = true := by decide +kernel
theorem tile_47_5 : tile 47 5 = true := by decide +kernel
theorem tile_47_6 : tile 47 6 = true := by decide +kernel
theorem tile_47_7 : tile 47 7 = true := by decide +kernel
theorem tile_47_8 : tile 47 8 = true := by decide +kernel
theorem tile_47_9 : tile 47 9 = true := by decide +kernel
theorem tile_47_10 : tile 47 10 = true := by decide +kernel
theorem tile_47_11 : tile 47 11 = true := by decide +kernel
theorem tile_47_12 : tile 47 12 = true := by decide +kernel
theorem tile_47_13 : tile 47 13 = true := by decide +kernel
theorem tile_47_14 : tile 47 14 = true := by decide +kernel
theorem tile_47_15 : tile 47 15 = true := by decide +kernel

lemma quarter_47_0 : ∀ j < 4, tile 47 (0+j) = true :=
  four (tile 47) 0 tile_47_0 tile_47_1 tile_47_2 tile_47_3

lemma quarter_47_1 : ∀ j < 4, tile 47 (4+j) = true :=
  four (tile 47) 4 tile_47_4 tile_47_5 tile_47_6 tile_47_7

lemma quarter_47_2 : ∀ j < 4, tile 47 (8+j) = true :=
  four (tile 47) 8 tile_47_8 tile_47_9 tile_47_10 tile_47_11

lemma quarter_47_3 : ∀ j < 4, tile 47 (12+j) = true :=
  four (tile 47) 12 tile_47_12 tile_47_13 tile_47_14 tile_47_15

theorem row_47 : Row 47 :=
  sixteen (tile 47) quarter_47_0 quarter_47_1 quarter_47_2 quarter_47_3

end PachSelection.Orthant.Star
