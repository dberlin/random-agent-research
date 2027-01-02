module

public import SignedProductGrid
public import SignedGateLarge

@[expose] public section
namespace SphericalCovering.SignedProductGridLarge
open SignedGate

/-- The large-row variance prices, in thousandths. -/
def price : ℕ → ℕ
  | 6 => 2010
  | 7 => 2120
  | 8 => 2310
  | 10 => 2460
  | 12 => 2640
  | 15 => 2870
  | 20 => 3160
  | 30 => 3460
  | 50 => 3750
  | _ => 4006

def rebate (k : ℕ) : ℕ := if k < 20 then 4 else if k < 50 then 7 else 9

noncomputable def m₂ (i : Large) : ℝ := (price i.first:ℝ)/1000

end SphericalCovering.SignedProductGridLarge
