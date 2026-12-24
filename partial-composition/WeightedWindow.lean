module
public import WeightedRectangle

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Window

/-- Truncate the reciprocal inside the gap. -/
def recip (L : ℕ) (d : ℝ) : ℝ := if (L : ℝ) ≤ |d| then 1 / d else 0

def left (L a j : ℕ) : ℝ := if a ≤ j ∧ j < a+L then 1 / (L : ℝ) else 0

def ramp (L a j : ℕ) : ℝ := left L a j * ((a+L-1-j : ℕ) : ℝ) / L

def right (L b j : ℕ) : ℝ := recip L ((b : ℝ) - j)

def slope (L b j : ℕ) : ℝ := -(L : ℝ) * right L b j * right L b (j+1)

end PartialComposition.Weighted.Window
