module

public import SymmetryCenter
public import PachPropositionFour

@[expose] public section
noncomputable section
namespace PachSelection.OrthantWitness
open MeasureTheory Finset

/-- The one-body input of Proposition 4, without external hypotheses. -/
theorem fu_li (d : ℕ) : FuLi d := by
  intro b _ hb C hc hv hi
  obtain ⟨x,hx⟩ := Symmetry.attained d C hc hv hi
  exact ⟨x,(mul_le_mul_of_nonneg_right hb.le measureReal_nonneg).trans hx⟩

/-- Proposition 4 with the exact ratio of binomial coefficients,
    for every measurable separated family on the full sphere. -/
theorem separated_exact {d : ℕ} (hd : 0 < d) (A : Fin d → Set (Sphere d))
    (ha : ∀ i, MeasurableSet (A i)) (h : Separated A) :
    (∏ i, sphericalMass (A i))^(1/(d:ℝ)) ≤
      2^d/(symmetryFactor d*d.factorial*ballKappa d) :=
  separated_mass hd (symmetryFactor_pos d) (Symmetry.attained d) A ha h

end PachSelection.OrthantWitness
