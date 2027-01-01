module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_86_0 : tile 86 0 = true := by decide +kernel
theorem tile_86_1 : tile 86 1 = true := by decide +kernel
theorem tile_86_2 : tile 86 2 = true := by decide +kernel
theorem tile_86_3 : tile 86 3 = true := by decide +kernel
theorem tile_86_4 : tile 86 4 = true := by decide +kernel
theorem tile_86_5 : tile 86 5 = true := by decide +kernel
theorem tile_86_6 : tile 86 6 = true := by decide +kernel
theorem tile_86_7 : tile 86 7 = true := by decide +kernel
theorem tile_86_8 : tile 86 8 = true := by decide +kernel
theorem tile_86_9 : tile 86 9 = true := by decide +kernel
theorem tile_86_10 : tile 86 10 = true := by decide +kernel
theorem tile_86_11 : tile 86 11 = true := by decide +kernel
theorem tile_86_12 : tile 86 12 = true := by decide +kernel
theorem tile_86_13 : tile 86 13 = true := by decide +kernel
theorem tile_86_14 : tile 86 14 = true := by decide +kernel
theorem tile_86_15 : tile 86 15 = true := by decide +kernel

lemma quarter_86_0 : ∀ j < 4, tile 86 (0+j) = true :=
  four (tile 86) 0 tile_86_0 tile_86_1 tile_86_2 tile_86_3

lemma quarter_86_1 : ∀ j < 4, tile 86 (4+j) = true :=
  four (tile 86) 4 tile_86_4 tile_86_5 tile_86_6 tile_86_7

lemma quarter_86_2 : ∀ j < 4, tile 86 (8+j) = true :=
  four (tile 86) 8 tile_86_8 tile_86_9 tile_86_10 tile_86_11

lemma quarter_86_3 : ∀ j < 4, tile 86 (12+j) = true :=
  four (tile 86) 12 tile_86_12 tile_86_13 tile_86_14 tile_86_15

theorem row_86 : Row 86 :=
  sixteen (tile 86) quarter_86_0 quarter_86_1 quarter_86_2 quarter_86_3

theorem tile_87_0 : tile 87 0 = true := by decide +kernel
theorem tile_87_1 : tile 87 1 = true := by decide +kernel
theorem tile_87_2 : tile 87 2 = true := by decide +kernel
theorem tile_87_3 : tile 87 3 = true := by decide +kernel
theorem tile_87_4 : tile 87 4 = true := by decide +kernel
theorem tile_87_5 : tile 87 5 = true := by decide +kernel
theorem tile_87_6 : tile 87 6 = true := by decide +kernel
theorem tile_87_7 : tile 87 7 = true := by decide +kernel
theorem tile_87_8 : tile 87 8 = true := by decide +kernel
theorem tile_87_9 : tile 87 9 = true := by decide +kernel
theorem tile_87_10 : tile 87 10 = true := by decide +kernel
theorem tile_87_11 : tile 87 11 = true := by decide +kernel
theorem tile_87_12 : tile 87 12 = true := by decide +kernel
theorem tile_87_13 : tile 87 13 = true := by decide +kernel
theorem tile_87_14 : tile 87 14 = true := by decide +kernel
theorem tile_87_15 : tile 87 15 = true := by decide +kernel

lemma quarter_87_0 : ∀ j < 4, tile 87 (0+j) = true :=
  four (tile 87) 0 tile_87_0 tile_87_1 tile_87_2 tile_87_3

lemma quarter_87_1 : ∀ j < 4, tile 87 (4+j) = true :=
  four (tile 87) 4 tile_87_4 tile_87_5 tile_87_6 tile_87_7

lemma quarter_87_2 : ∀ j < 4, tile 87 (8+j) = true :=
  four (tile 87) 8 tile_87_8 tile_87_9 tile_87_10 tile_87_11

lemma quarter_87_3 : ∀ j < 4, tile 87 (12+j) = true :=
  four (tile 87) 12 tile_87_12 tile_87_13 tile_87_14 tile_87_15

theorem row_87 : Row 87 :=
  sixteen (tile 87) quarter_87_0 quarter_87_1 quarter_87_2 quarter_87_3

end PachSelection.Orthant.Star
