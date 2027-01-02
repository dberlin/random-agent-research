module

public import AngularFamilyCoeffs

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Dot

/-- Midpoint and absolute radius in units of 2⁻ᵇ. The precision is shared
by all terms of a signed row, but may change between radial orders. -/
structure Ball where
  mid : ℤ
  err : ℕ

def Ball.Has (v : Ball) (b : ℕ) (x : ℝ) : Prop :=
  |(2:ℝ)^b*x-v.mid| ≤ (v.err:ℝ)

/-- Unshifted coefficient streams, with indices as in `Radial`. Entries
past the truncation index or before a shift are never consulted. -/
structure Samples where
  G : ℕ → Ball
  M : ℕ → ℕ → ℕ → Ball
  X : ℕ → ℕ → ℕ → Ball

/-- A row uses only 32 consecutive orders. -/
structure Samples.Valid (s : Samples) (b i : ℕ) : Prop where
  G : i < 1121 → (s.G i).Has b (Radial.G i)
  M : ∀ m ≤ 31, ∀ j ≤ m, ∀ l ≤ i, i ≤ l+30 → l < 1122 → (s.M m j l).Has b (Radial.M m j l)
  X : ∀ m ≤ 31, ∀ j ≤ m, ∀ l ≤ i, i ≤ l+31 → l < 1121 → (s.X m j l).Has b (Radial.X m j l)

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Dot
