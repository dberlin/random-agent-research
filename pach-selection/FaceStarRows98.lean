module

public import FaceStarHalf

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_98_0 : tile 98 0 = true := by decide +kernel
theorem tile_98_1 : tile 98 1 = true := by decide +kernel
theorem tile_98_2 : tile 98 2 = true := by decide +kernel
theorem tile_98_3 : tile 98 3 = true := by decide +kernel
theorem tile_98_4 : tile 98 4 = true := by decide +kernel
theorem tile_98_5 : tile 98 5 = true := by decide +kernel
theorem tile_98_6 : tile 98 6 = true := by decide +kernel
theorem tile_98_7 : tile 98 7 = true := by decide +kernel
theorem tile_98_8 : tile 98 8 = true := by decide +kernel
theorem tile_98_9 : tile 98 9 = true := by decide +kernel
theorem tile_98_10 : tile 98 10 = true := by decide +kernel
theorem tile_98_11 : tile 98 11 = true := by decide +kernel
theorem tile_98_12 : tile 98 12 = true := by decide +kernel
theorem tile_98_13 : tile 98 13 = true := by decide +kernel
theorem tile_98_14 : tile 98 14 = true := by decide +kernel
theorem tile_98_15 : tile 98 15 = true := by decide +kernel

lemma quarter_98_0 : ∀ j < 4, tile 98 (0+j) = true :=
  four (tile 98) 0 tile_98_0 tile_98_1 tile_98_2 tile_98_3

lemma quarter_98_1 : ∀ j < 4, tile 98 (4+j) = true :=
  four (tile 98) 4 tile_98_4 tile_98_5 tile_98_6 tile_98_7

lemma quarter_98_2 : ∀ j < 4, tile 98 (8+j) = true :=
  four (tile 98) 8 tile_98_8 tile_98_9 tile_98_10 tile_98_11

lemma quarter_98_3 : ∀ j < 4, tile 98 (12+j) = true :=
  four (tile 98) 12 tile_98_12 tile_98_13 tile_98_14 tile_98_15

theorem row_98 : Row 98 :=
  sixteen (tile 98) quarter_98_0 quarter_98_1 quarter_98_2 quarter_98_3

theorem tile_99_0 : tile 99 0 = true := by decide +kernel
theorem tile_99_1 : tile 99 1 = true := by decide +kernel
theorem tile_99_2 : tile 99 2 = true := by decide +kernel
theorem tile_99_3 : tile 99 3 = true := by decide +kernel
theorem tile_99_4 : tile 99 4 = true := by decide +kernel
theorem tile_99_5 : tile 99 5 = true := by decide +kernel
theorem tile_99_6 : tile 99 6 = true := by decide +kernel
theorem tile_99_7 : tile 99 7 = true := by decide +kernel

lemma quarter_99_0 : ∀ j < 4, tile 99 (0+j) = true :=
  four (tile 99) 0 tile_99_0 tile_99_1 tile_99_2 tile_99_3

lemma quarter_99_1 : ∀ j < 4, tile 99 (4+j) = true :=
  four (tile 99) 4 tile_99_4 tile_99_5 tile_99_6 tile_99_7

theorem row_99 : Row 99 :=
  sixteen (tile 99) quarter_99_0 quarter_99_1
    (fun j hj => half_99_1 j (by omega)) (by
      intro j hj
      rw [show 12+j = 8+(4+j) by omega]
      exact half_99_1 (4+j) (by omega))

end PachSelection.Orthant.Star
