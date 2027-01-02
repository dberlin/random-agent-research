module

public import ChartMiddleCoupledBatch46

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block
open ChartGaussian.Moments

/-- All centers and radii here are in K units. -/
structure Panel where
  center : ℚ
  radius : ℚ
  D : Coupled.Dyad
  P : Coupled.Dyad
  law : Coupled.Proposal

noncomputable def Panel.value (p : Panel) (z : ℝ) : ℝ := p.center+p.radius*z

structure Panel.Good (p : Panel) : Prop where
  price : ∀ z : ℝ, |z| ≤ 1 → ∃ D P : ℝ, p.D.ball.Has z D ∧ p.P.ball.Has z P ∧
    regularPrice 46 (p.value z) = 46 + P/D
  regular : ∀ z : ℝ, |z| ≤ 1 → ∀ w : Fin 4 ↪ Fin 46, Certified (fun F => RegularChecks F
    (((p.law.law.signed 5).choice 5 w z).input 9 (2/1000)) (p.value z))

end SphericalCovering.ChartMiddle.Block
