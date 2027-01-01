module

public import FaceStarAssemble
public import FaceStarFirst

@[expose] public section
namespace PachSelection.Orthant.Star

theorem tile_99_8 : tile 99 8 = true := by decide +kernel
theorem tile_99_9 : tile 99 9 = true := by decide +kernel
theorem tile_99_10 : tile 99 10 = true := by decide +kernel
theorem tile_99_11 : tile 99 11 = true := by decide +kernel
theorem tile_99_12 : tile 99 12 = true := by decide +kernel
theorem tile_99_13 : tile 99 13 = true := by decide +kernel
theorem tile_99_14 : tile 99 14 = true := by decide +kernel

theorem quarter_99_2 : ∀ j < 4, tile 99 (8+j) = true :=
  four (tile 99) 8 tile_99_8 tile_99_9 tile_99_10 tile_99_11

theorem quarter_99_3 : ∀ j < 4, tile 99 (12+j) = true :=
  four (tile 99) 12 tile_99_12 tile_99_13 tile_99_14 tile_99_15

theorem half_99_1 : ∀ j < 8, tile 99 (8+j) = true := by
  intro j hj
  rcases lt_or_ge j 4 with h|h
  · exact quarter_99_2 j h
  rw [show 8+j = 12+(j-4) by omega]
  exact quarter_99_3 (j-4) (by omega)

end PachSelection.Orthant.Star
