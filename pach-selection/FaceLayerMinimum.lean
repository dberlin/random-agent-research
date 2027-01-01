module

public import FaceLayerGram
public import FaceClippedMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open GramLift.Layer Real Finset
variable {n q : ℕ} (T : FacetSimplex n)

/-- The logarithmic range reduced to the two analytic estimates on each
principal subfamily, under the assumption that no strict witness exists. -/
theorem logarithmic_of_tests (hq : 4 ≤ q) (hqn : q ≤ n)
    (hs : 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ (n:ℝ)+2-q)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2)
    (ht : benchmark hqn ≤ T.minimumAngle hqn →
      RowTests T.weights.signedEntry q (π*((q:ℝ)/((n:ℝ)+2-q)))) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  rcases lt_or_ge (T.minimumAngle hqn) (benchmark hqn) with hs'|hs'
  · exact ⟨hs'.le,⟨fun e => (hs'.ne e).elim,T.minimum_regular hqn⟩⟩
  have hx (i j) : 0 ≤ T.weights.signedEntry i j := by
    rw [FacetWeights.signedEntry]
    split
    · exact le_rfl
    next h => exact neg_nonneg.mpr ((T.dihedral_nonobtuse i j).mp (hd i j h))
  exact T.gram_restricted_minimum hq hqn (T.weights.logarithmic_gram hq hqn hs hx (ht hs'))

end PachSelection.FacetSimplex
