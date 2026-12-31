module

public import PlackettPublic
public import PachTheoremFourteen

@[expose] public section
noncomputable section
namespace PachSelection.Spherical

/-- Theorem 14 with the correlation interpolation theorem discharged. -/
theorem maximin_volume {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ r ∈ Set.Ioo (-(1:ℝ)/3) 1, ∃ R : Simplex 4, R.Regular r ∧ R.volume = p ∧
      ∀ S : Simplex 4, S.volume = p → S.minimum ≤ R.minimum ∧
        (S.minimum = R.minimum ↔ S.Congruent R) :=
  theorem14 (Orthant.plackett _) hp hp'

end PachSelection.Spherical
