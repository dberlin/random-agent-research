module

import all AngularRootDiagonal
import all AngularRootCharge
public import AngularRootMiddle

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open AngularBands AngularBands.Polynomial

/-- The residual budget is independent of the cone comparisons. In particular,
it is available to bound the two rays before proving the cone inequalities. -/
theorem residuals : proposal.Budgets 46 6.5 := by
  have h₁ := (Expansion.close_of_passes Expansion.price_has Expansion.price).matches
    (by decide +kernel) (Expansion.eval_first (by decide) _ _)
  have h₂ := (Expansion.close_of_passes Expansion.partial_has Expansion.variation).matches
    (by decide +kernel) (Expansion.eval_second (by decide) _ _ _)
  have h₃ := (Expansion.close_of_passes Expansion.balance_has Expansion.balance).matches
    (by decide +kernel) (Expansion.eval_third (by decide) _ _)
  refine Polynomial.Checks.budgets (R := .initial) ?_ (by norm_num [Band.Covers, Band.row])
  refine ⟨small, Ticks.widen (h₁.bound Ticks.charges.1) ?_ ?_ ?_,
    (Ticks.widen (c := 1) (h₂.bound Ticks.charges.2.1) ?_ ?_ ?_).toOne,
    (Ticks.widen (c := 1) (h₃.bound Ticks.charges.2.2) ?_ ?_ ?_).toOne⟩ <;> norm_num

theorem of_middle (h : Middle) : AngularInputs 46 6.5 .initial :=
  inputs_below residuals (h.below residuals)

theorem of_controls (h : Controls) : AngularInputs 46 6.5 .initial :=
  of_middle (h.middle residuals)

end SphericalCovering.AngularLoss.AngularRoot.Cell
