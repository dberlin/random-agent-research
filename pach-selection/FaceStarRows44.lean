module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_44_0 : tile 44 0 = true := by decide +kernel
theorem tile_44_1 : tile 44 1 = true := by decide +kernel
theorem tile_44_2 : tile 44 2 = true := by decide +kernel
theorem tile_44_3 : tile 44 3 = true := by decide +kernel
theorem tile_44_4 : tile 44 4 = true := by decide +kernel
theorem tile_44_5 : tile 44 5 = true := by decide +kernel
theorem tile_44_6 : tile 44 6 = true := by decide +kernel
theorem tile_44_7 : tile 44 7 = true := by decide +kernel
theorem tile_44_8 : tile 44 8 = true := by decide +kernel
theorem tile_44_9 : tile 44 9 = true := by decide +kernel
theorem tile_44_10 : tile 44 10 = true := by decide +kernel
theorem tile_44_11 : tile 44 11 = true := by decide +kernel
theorem tile_44_12 : tile 44 12 = true := by decide +kernel
theorem tile_44_13 : tile 44 13 = true := by decide +kernel
theorem tile_44_14 : tile 44 14 = true := by decide +kernel
theorem tile_44_15 : tile 44 15 = true := by decide +kernel

lemma quarter_44_0 : ∀ j < 4, tile 44 (0+j) = true :=
  four (tile 44) 0 tile_44_0 tile_44_1 tile_44_2 tile_44_3

lemma quarter_44_1 : ∀ j < 4, tile 44 (4+j) = true :=
  four (tile 44) 4 tile_44_4 tile_44_5 tile_44_6 tile_44_7

lemma quarter_44_2 : ∀ j < 4, tile 44 (8+j) = true :=
  four (tile 44) 8 tile_44_8 tile_44_9 tile_44_10 tile_44_11

lemma quarter_44_3 : ∀ j < 4, tile 44 (12+j) = true :=
  four (tile 44) 12 tile_44_12 tile_44_13 tile_44_14 tile_44_15

theorem row_44 : Row 44 :=
  sixteen (tile 44) quarter_44_0 quarter_44_1 quarter_44_2 quarter_44_3

theorem tile_45_0 : tile 45 0 = true := by decide +kernel
theorem tile_45_1 : tile 45 1 = true := by decide +kernel
theorem tile_45_2 : tile 45 2 = true := by decide +kernel
theorem tile_45_3 : tile 45 3 = true := by decide +kernel
theorem tile_45_4 : tile 45 4 = true := by decide +kernel
theorem tile_45_5 : tile 45 5 = true := by decide +kernel
theorem tile_45_6 : tile 45 6 = true := by decide +kernel
theorem tile_45_7 : tile 45 7 = true := by decide +kernel
theorem tile_45_8 : tile 45 8 = true := by decide +kernel
theorem tile_45_9 : tile 45 9 = true := by decide +kernel
theorem tile_45_10 : tile 45 10 = true := by decide +kernel
theorem tile_45_11 : tile 45 11 = true := by decide +kernel
theorem tile_45_12 : tile 45 12 = true := by decide +kernel
theorem tile_45_13 : tile 45 13 = true := by decide +kernel
theorem tile_45_14 : tile 45 14 = true := by decide +kernel
theorem tile_45_15 : tile 45 15 = true := by decide +kernel

lemma quarter_45_0 : ∀ j < 4, tile 45 (0+j) = true :=
  four (tile 45) 0 tile_45_0 tile_45_1 tile_45_2 tile_45_3

lemma quarter_45_1 : ∀ j < 4, tile 45 (4+j) = true :=
  four (tile 45) 4 tile_45_4 tile_45_5 tile_45_6 tile_45_7

lemma quarter_45_2 : ∀ j < 4, tile 45 (8+j) = true :=
  four (tile 45) 8 tile_45_8 tile_45_9 tile_45_10 tile_45_11

lemma quarter_45_3 : ∀ j < 4, tile 45 (12+j) = true :=
  four (tile 45) 12 tile_45_12 tile_45_13 tile_45_14 tile_45_15

theorem row_45 : Row 45 :=
  sixteen (tile 45) quarter_45_0 quarter_45_1 quarter_45_2 quarter_45_3

end PachSelection.Orthant.Star
