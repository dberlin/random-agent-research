module

public import SignedProductGridLargeCheck

@[expose] public section
namespace SphericalCovering.SignedProductGridLarge

/-- Consecutive interval widths in units of 1/40000. -/
def widths1 : List ℕ := [
  12, 12, 10, 6, 6, 7, 7, 8, 8, 9, 10, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12,
  12, 12, 12, 24, 25, 27, 28, 28, 28, 28, 28, 28, 28, 27, 27, 27, 27, 27, 27, 27, 27, 27,
  27, 27, 27, 18, 5, 5, 5, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11, 11, 12, 13, 14,
  14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 26, 26, 26, 25, 25, 25, 25, 25, 25, 25, 25,
  25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 6, 6, 6, 6, 7, 7, 7, 8, 8, 9, 9, 9,
  10, 10, 11, 12, 12, 13, 13, 14, 15, 16, 16, 17, 18, 19, 20, 21, 22, 23, 24, 24, 24, 24,
  24, 24, 24, 24, 24, 24, 24, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 17,
  6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13, 14, 14, 15,
  16, 16, 17]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked1 : check 5082 2070 widths1 := by decide +kernel

end SphericalCovering.SignedProductGridLarge
