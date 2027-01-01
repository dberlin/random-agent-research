module

public import FaceStarAssemble

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_76_0 : tile 76 0 = true := by decide +kernel
theorem tile_76_1 : tile 76 1 = true := by decide +kernel
theorem tile_76_2 : tile 76 2 = true := by decide +kernel
theorem tile_76_3 : tile 76 3 = true := by decide +kernel
theorem tile_76_4 : tile 76 4 = true := by decide +kernel
theorem tile_76_5 : tile 76 5 = true := by decide +kernel
theorem tile_76_6 : tile 76 6 = true := by decide +kernel
theorem tile_76_7 : tile 76 7 = true := by decide +kernel
theorem tile_76_8 : tile 76 8 = true := by decide +kernel
theorem tile_76_9 : tile 76 9 = true := by decide +kernel
theorem tile_76_10 : tile 76 10 = true := by decide +kernel
theorem tile_76_11 : tile 76 11 = true := by decide +kernel
theorem tile_76_12 : tile 76 12 = true := by decide +kernel
theorem tile_76_13 : tile 76 13 = true := by decide +kernel
theorem tile_76_14 : tile 76 14 = true := by decide +kernel
theorem tile_76_15 : tile 76 15 = true := by decide +kernel

lemma quarter_76_0 : ∀ j < 4, tile 76 (0+j) = true :=
  four (tile 76) 0 tile_76_0 tile_76_1 tile_76_2 tile_76_3

lemma quarter_76_1 : ∀ j < 4, tile 76 (4+j) = true :=
  four (tile 76) 4 tile_76_4 tile_76_5 tile_76_6 tile_76_7

lemma quarter_76_2 : ∀ j < 4, tile 76 (8+j) = true :=
  four (tile 76) 8 tile_76_8 tile_76_9 tile_76_10 tile_76_11

lemma quarter_76_3 : ∀ j < 4, tile 76 (12+j) = true :=
  four (tile 76) 12 tile_76_12 tile_76_13 tile_76_14 tile_76_15

theorem row_76 : Row 76 :=
  sixteen (tile 76) quarter_76_0 quarter_76_1 quarter_76_2 quarter_76_3

theorem tile_77_0 : tile 77 0 = true := by decide +kernel
theorem tile_77_1 : tile 77 1 = true := by decide +kernel
theorem tile_77_2 : tile 77 2 = true := by decide +kernel
theorem tile_77_3 : tile 77 3 = true := by decide +kernel
theorem tile_77_4 : tile 77 4 = true := by decide +kernel
theorem tile_77_5 : tile 77 5 = true := by decide +kernel
theorem tile_77_6 : tile 77 6 = true := by decide +kernel
theorem tile_77_7 : tile 77 7 = true := by decide +kernel
theorem tile_77_8 : tile 77 8 = true := by decide +kernel
theorem tile_77_9 : tile 77 9 = true := by decide +kernel
theorem tile_77_10 : tile 77 10 = true := by decide +kernel
theorem tile_77_11 : tile 77 11 = true := by decide +kernel
theorem tile_77_12 : tile 77 12 = true := by decide +kernel
theorem tile_77_13 : tile 77 13 = true := by decide +kernel
theorem tile_77_14 : tile 77 14 = true := by decide +kernel
theorem tile_77_15 : tile 77 15 = true := by decide +kernel

lemma quarter_77_0 : ∀ j < 4, tile 77 (0+j) = true :=
  four (tile 77) 0 tile_77_0 tile_77_1 tile_77_2 tile_77_3

lemma quarter_77_1 : ∀ j < 4, tile 77 (4+j) = true :=
  four (tile 77) 4 tile_77_4 tile_77_5 tile_77_6 tile_77_7

lemma quarter_77_2 : ∀ j < 4, tile 77 (8+j) = true :=
  four (tile 77) 8 tile_77_8 tile_77_9 tile_77_10 tile_77_11

lemma quarter_77_3 : ∀ j < 4, tile 77 (12+j) = true :=
  four (tile 77) 12 tile_77_12 tile_77_13 tile_77_14 tile_77_15

theorem row_77 : Row 77 :=
  sixteen (tile 77) quarter_77_0 quarter_77_1 quarter_77_2 quarter_77_3

end PachSelection.Orthant.Star
