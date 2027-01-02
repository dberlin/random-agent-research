module

public import SignedProductGridLargeCheck

@[expose] public section
namespace SphericalCovering.SignedProductGridLarge

/-- Consecutive interval widths in units of 1/40000. -/
def widths0 : List ℕ := [
  1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5, 6, 7, 8, 10, 12, 14, 15, 15, 15, 15,
  15, 14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 11, 4, 5, 5, 6, 7, 8, 10, 11, 12, 12,
  12, 12, 12, 12, 12, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 10, 10, 10, 10, 10, 10,
  10, 10, 10, 10, 10, 9, 9, 9, 9, 9, 7, 4, 5, 5, 6, 7, 8, 9, 9, 9, 9, 9,
  8, 8, 8, 8, 8, 8, 19, 19, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 17, 17, 17,
  17, 17, 17, 17, 17, 16, 16, 16, 16, 16, 13, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 14,
  15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14,
  14, 14, 14, 14, 14, 14, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
  13, 13, 13]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem checked0 : check 2070 0 widths0 := by decide +kernel

end SphericalCovering.SignedProductGridLarge
