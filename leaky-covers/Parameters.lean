module

public import Basic

@[expose] public section

namespace LeakyCovers
noncomputable section

def exponentD (A ρ : ℝ) : ℝ :=
  16 * (draws A ρ : ℝ) * Real.log (4*A) / Real.log 2

def budgetB (A : ℝ) : ℕ :=
  ⌊Real.log A / (Real.log 2 / 4 - Real.log (17/16))⌋₊ + 1

end
end LeakyCovers
