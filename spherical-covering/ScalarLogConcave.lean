module

public import AngularEntropy

@[expose] public section

namespace SphericalCovering.AngularLoss

open MeasureTheory

structure PLTest (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  pos : ∀ x, 0 < f x
  upper : ∀ x, f x ≤ 1

/-- Functional Prékopa–Leindler on positive continuous tests bounded by one.
This formulation also covers point masses. -/
def ScalarLogConcave (ν : Measure ℝ) : Prop :=
  ∀ (f g h : ℝ → ℝ) (t : ℝ), 0 < t → t < 1 → PLTest f → PLTest g → PLTest h →
    (∀ x y, f x ^ (1-t) * g y ^ t ≤ h ((1-t)*x + t*y)) →
    (∫ x, f x ∂ν) ^ (1-t) * (∫ x, g x ∂ν) ^ t ≤ ∫ x, h x ∂ν

end SphericalCovering.AngularLoss
