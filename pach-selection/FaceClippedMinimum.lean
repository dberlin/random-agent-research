module

public import FaceClippedGain
public import FaceRestrictedSmall

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights FacetWeights.Clipped
variable {n q : ℕ} (T : FacetSimplex n)

theorem restricted_high_minimum (hq : 4 ≤ q) (hqn : q ≤ n)
    (hw : ∃ i, 0.001 < (q:ℝ)*T.weights.w i)
    (hx : Restricted q 0.0001 T.weights.signedEntry) (hX : SmallPositive T.weights q) :
    T.minimumAngle hqn < benchmark hqn := by
  obtain ⟨I,hi,t,ht,h⟩ := restricted_high_trial hw hq hqn hx hX
  rw [benchmark_eq hqn hi]
  exact (T.minimum_le hqn hi).trans_lt (T.angle_of_trial (by omega) (by omega)
    (fun i => zero_lt_one.trans_le (ht i)) h)

/-- Explicit signed Gram theorem, with the nonnegative-block condition
required only when at least one area exceeds the cutoff. -/
theorem gram_restricted_minimum (hq : 4 ≤ q) (hqn : q ≤ n) (hg : T.weights.GramRestricted q) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  obtain ⟨hx,hX⟩ := hg
  by_cases hw : ∀ i, (q:ℝ)*T.weights.w i ≤ 0.001
  · exact T.restricted_small_minimum hq hqn hw hx
  have hp := hX.resolve_left hw
  push Not at hw
  have hh := T.restricted_high_minimum hq hqn hw hx hp
  exact ⟨hh.le,⟨fun he => (hh.ne he).elim,T.minimum_regular hqn⟩⟩

theorem tight_restricted_minimum (hq : 4 ≤ q) (hqn : q ≤ n)
    (hx : Restricted q 0.00000001 T.weights.signedEntry) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) :=
  T.gram_restricted_minimum hq hqn (T.weights.gram_of_restricted hx)

end PachSelection.FacetSimplex
