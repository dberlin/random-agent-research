module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_68_0 : tile 68 0 = true := by decide +kernel
theorem tile_68_1 : tile 68 1 = true := by decide +kernel
theorem tile_68_2 : tile 68 2 = true := by decide +kernel
theorem tile_68_3 : tile 68 3 = true := by decide +kernel
theorem tile_68_4 : tile 68 4 = true := by decide +kernel
theorem tile_68_5 : tile 68 5 = true := by decide +kernel
theorem tile_68_6 : tile 68 6 = true := by decide +kernel
theorem tile_68_7 : tile 68 7 = true := by decide +kernel
theorem tile_68_8 : tile 68 8 = true := by decide +kernel
theorem tile_68_9 : tile 68 9 = true := by decide +kernel
theorem tile_68_10 : tile 68 10 = true := by decide +kernel
theorem tile_68_11 : tile 68 11 = true := by decide +kernel
theorem tile_68_12 : tile 68 12 = true := by decide +kernel
theorem tile_68_13 : tile 68 13 = true := by decide +kernel
theorem tile_68_14 : tile 68 14 = true := by decide +kernel
theorem tile_68_15 : tile 68 15 = true := by decide +kernel

lemma quarter_68_0 : ∀ j < 4, tile 68 (0+j) = true :=
  four (tile 68) 0 tile_68_0 tile_68_1 tile_68_2 tile_68_3

lemma quarter_68_1 : ∀ j < 4, tile 68 (4+j) = true :=
  four (tile 68) 4 tile_68_4 tile_68_5 tile_68_6 tile_68_7

lemma quarter_68_2 : ∀ j < 4, tile 68 (8+j) = true :=
  four (tile 68) 8 tile_68_8 tile_68_9 tile_68_10 tile_68_11

lemma quarter_68_3 : ∀ j < 4, tile 68 (12+j) = true :=
  four (tile 68) 12 tile_68_12 tile_68_13 tile_68_14 tile_68_15

theorem row_68 : Row 68 :=
  sixteen (tile 68) quarter_68_0 quarter_68_1 quarter_68_2 quarter_68_3

theorem tile_69_0 : tile 69 0 = true := by decide +kernel
theorem tile_69_1 : tile 69 1 = true := by decide +kernel
theorem tile_69_2 : tile 69 2 = true := by decide +kernel
theorem tile_69_3 : tile 69 3 = true := by decide +kernel
theorem tile_69_4 : tile 69 4 = true := by decide +kernel
theorem tile_69_5 : tile 69 5 = true := by decide +kernel
theorem tile_69_6 : tile 69 6 = true := by decide +kernel
theorem tile_69_7 : tile 69 7 = true := by decide +kernel
theorem tile_69_8 : tile 69 8 = true := by decide +kernel
theorem tile_69_9 : tile 69 9 = true := by decide +kernel
theorem tile_69_10 : tile 69 10 = true := by decide +kernel
theorem tile_69_11 : tile 69 11 = true := by decide +kernel
theorem tile_69_12 : tile 69 12 = true := by decide +kernel
theorem tile_69_13 : tile 69 13 = true := by decide +kernel
theorem tile_69_14 : tile 69 14 = true := by decide +kernel
theorem tile_69_15 : tile 69 15 = true := by decide +kernel

lemma quarter_69_0 : ∀ j < 4, tile 69 (0+j) = true :=
  four (tile 69) 0 tile_69_0 tile_69_1 tile_69_2 tile_69_3

lemma quarter_69_1 : ∀ j < 4, tile 69 (4+j) = true :=
  four (tile 69) 4 tile_69_4 tile_69_5 tile_69_6 tile_69_7

lemma quarter_69_2 : ∀ j < 4, tile 69 (8+j) = true :=
  four (tile 69) 8 tile_69_8 tile_69_9 tile_69_10 tile_69_11

lemma quarter_69_3 : ∀ j < 4, tile 69 (12+j) = true :=
  four (tile 69) 12 tile_69_12 tile_69_13 tile_69_14 tile_69_15

theorem row_69 : Row 69 :=
  sixteen (tile 69) quarter_69_0 quarter_69_1 quarter_69_2 quarter_69_3

end PachSelection.Orthant.Star
