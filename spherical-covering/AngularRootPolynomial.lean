module

public import AngularRootCell
public import AngularBandsPolynomial

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open AngularBands AngularBands.Polynomial Finset Exterior.Slope

private def normTicks (row : List ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => normTicks row i + |row[i]?.getD 0|

private lemma normTicks_eq (row : List ℤ) (k : ℕ) :
    ∑ i ∈ range k, |coefficients row i| = (normTicks row k : ℝ) / scale := by
  induction k with
  | zero => simp [normTicks]
  | succ k ih =>
    rw [sum_range_succ, ih, normTicks, Int.cast_add, Int.cast_abs, add_div,
      coefficients, abs_div, abs_of_nonneg (Nat.cast_nonneg scale : (0 : ℝ) ≤ scale)]

private lemma row_small (row : List ℤ) (h : normTicks row 31 ≤ 10^40 * (scale : ℤ)) :
    ∑ i ∈ range 31, |coefficients row i| ≤ 10^40 := by
  rw [normTicks_eq, div_le_iff₀ (by norm_num [scale] : (0:ℝ) < scale)]
  exact_mod_cast h

theorem small : Small proposal := by
  refine ⟨by decide, ?_, row_small hRow (by decide +kernel), row_small cRow (by decide +kernel),
    row_small bRow (by decide +kernel)⟩
  norm_num [proposal, price, scale]

/-- At this parameter only the three signed polynomial enclosures and the
cone test are needed. Each enclosure includes the indicated derivatives. -/
theorem inputs_of_polynomials
    (h₁ : Two (N1 46 6.5 proposal.L 30 proposal.H) (0.999*1.5e-17) (0.999*8e-15) (0.999*8.5e-12))
    (h₂ : One (N2 46 6.5 proposal.L 30 proposal.H proposal.C) (0.999*1.2e-16) (0.999*2.5e-13))
    (h₃ : One (N3 46 6.5 30 proposal.C proposal.B) (0.999*3.2e-17) (0.999*8e-14))
    (hc : proposal.Cones .initial 46 6.5 0.75) : AngularInputs 46 6.5 .initial := by
  have h : Polynomial.Checks proposal 46 6.5 := ⟨small, h₁, h₂, h₃⟩
  exact inputs (h.budgets (R := .initial) (by norm_num [Band.Covers,Band.row])) hc

end SphericalCovering.AngularLoss.AngularRoot.Cell
