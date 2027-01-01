module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_52_0 : tile 52 0 = true := by decide +kernel
theorem tile_52_1 : tile 52 1 = true := by decide +kernel
theorem tile_52_2 : tile 52 2 = true := by decide +kernel
theorem tile_52_3 : tile 52 3 = true := by decide +kernel
theorem tile_52_4 : tile 52 4 = true := by decide +kernel
theorem tile_52_5 : tile 52 5 = true := by decide +kernel
theorem tile_52_6 : tile 52 6 = true := by decide +kernel
theorem tile_52_7 : tile 52 7 = true := by decide +kernel
theorem tile_52_8 : tile 52 8 = true := by decide +kernel
theorem tile_52_9 : tile 52 9 = true := by decide +kernel
theorem tile_52_10 : tile 52 10 = true := by decide +kernel
theorem tile_52_11 : tile 52 11 = true := by decide +kernel
theorem tile_52_12 : tile 52 12 = true := by decide +kernel
theorem tile_52_13 : tile 52 13 = true := by decide +kernel
theorem tile_52_14 : tile 52 14 = true := by decide +kernel
theorem tile_52_15 : tile 52 15 = true := by decide +kernel

lemma quarter_52_0 : ∀ j < 4, tile 52 (0+j) = true :=
  four (tile 52) 0 tile_52_0 tile_52_1 tile_52_2 tile_52_3

lemma quarter_52_1 : ∀ j < 4, tile 52 (4+j) = true :=
  four (tile 52) 4 tile_52_4 tile_52_5 tile_52_6 tile_52_7

lemma quarter_52_2 : ∀ j < 4, tile 52 (8+j) = true :=
  four (tile 52) 8 tile_52_8 tile_52_9 tile_52_10 tile_52_11

lemma quarter_52_3 : ∀ j < 4, tile 52 (12+j) = true :=
  four (tile 52) 12 tile_52_12 tile_52_13 tile_52_14 tile_52_15

theorem row_52 : Row 52 :=
  sixteen (tile 52) quarter_52_0 quarter_52_1 quarter_52_2 quarter_52_3

theorem tile_53_0 : tile 53 0 = true := by decide +kernel
theorem tile_53_1 : tile 53 1 = true := by decide +kernel
theorem tile_53_2 : tile 53 2 = true := by decide +kernel
theorem tile_53_3 : tile 53 3 = true := by decide +kernel
theorem tile_53_4 : tile 53 4 = true := by decide +kernel
theorem tile_53_5 : tile 53 5 = true := by decide +kernel
theorem tile_53_6 : tile 53 6 = true := by decide +kernel
theorem tile_53_7 : tile 53 7 = true := by decide +kernel
theorem tile_53_8 : tile 53 8 = true := by decide +kernel
theorem tile_53_9 : tile 53 9 = true := by decide +kernel
theorem tile_53_10 : tile 53 10 = true := by decide +kernel
theorem tile_53_11 : tile 53 11 = true := by decide +kernel
theorem tile_53_12 : tile 53 12 = true := by decide +kernel
theorem tile_53_13 : tile 53 13 = true := by decide +kernel
theorem tile_53_14 : tile 53 14 = true := by decide +kernel
theorem tile_53_15 : tile 53 15 = true := by decide +kernel

lemma quarter_53_0 : ∀ j < 4, tile 53 (0+j) = true :=
  four (tile 53) 0 tile_53_0 tile_53_1 tile_53_2 tile_53_3

lemma quarter_53_1 : ∀ j < 4, tile 53 (4+j) = true :=
  four (tile 53) 4 tile_53_4 tile_53_5 tile_53_6 tile_53_7

lemma quarter_53_2 : ∀ j < 4, tile 53 (8+j) = true :=
  four (tile 53) 8 tile_53_8 tile_53_9 tile_53_10 tile_53_11

lemma quarter_53_3 : ∀ j < 4, tile 53 (12+j) = true :=
  four (tile 53) 12 tile_53_12 tile_53_13 tile_53_14 tile_53_15

theorem row_53 : Row 53 :=
  sixteen (tile 53) quarter_53_0 quarter_53_1 quarter_53_2 quarter_53_3

end PachSelection.Orthant.Star
