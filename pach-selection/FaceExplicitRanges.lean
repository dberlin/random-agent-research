module

public import FaceSchurFinal
public import FacePositiveMinimum
public import FaceNonobtuseMinimum
public import FaceRowWeight

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real FacetWeights
variable {n q : ℕ} (T : FacetSimplex n)

theorem nonobtuse_explicit_minimum (hq : 4 ≤ q) (hqn : q ≤ n)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2)
    (hs : 4000*q^2 ≤ n+1 ∨ 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ (n:ℝ)+2-q) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  rcases hs with h|h
  · exact T.nonobtuse_quadratic_minimum hq hqn h hd
  exact T.nonobtuse_logarithmic_minimum hq hqn h hd

theorem max_entry_minimum (hq : 4 ≤ q) (hqn : q ≤ n)
    (hm : T.weights.M ≤ 1/(2000*((q:ℝ)-1))) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) :=
  T.positive_row_minimum hq hqn (T.weights.rows_of_max hq hm)

theorem signed_explicit_minimum (hq : 4 ≤ q) (hqn : q ≤ n)
    (hs : T.weights.M ≤ 1/(2000*((q:ℝ)-1)) ∨ Restricted q 0.00000001 T.weights.signedEntry) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) :=
  hs.elim (T.max_entry_minimum hq hqn) (T.tight_restricted_minimum hq hqn)

end PachSelection.FacetSimplex
