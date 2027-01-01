module

public import FaceLinearSmall
public import FaceLinearHeavy
public import FaceLinearBase

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights.Clipped Finset
variable {n q : ℕ} (T : FacetSimplex n)

/-- The nonobtuse branch of Theorem 13′. All block tests used in rounding
are derived at the first possible failure, not imposed on the simplex. -/
theorem nonobtuse_linear_minimum (hq : 2 ≤ q) (hqn : q ≤ n)
    (hδ : fraction n q ≤ 0.000000000001) (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  induction q using Nat.strong_induction_on generalizing n with
  | ind q ih =>
    by_cases hne : T.Regular
    · exact ⟨(T.minimum_regular hqn hne).le,fun _ => hne,T.minimum_regular hqn⟩
    suffices hs : T.minimumAngle hqn < benchmark hqn from
      ⟨hs.le,fun he => (hs.ne he).elim,T.minimum_regular hqn⟩
    rcases hq.eq_or_lt with e|hq
    · subst q; exact T.strict_pair_minimum hqn hne
    rcases (show 3 ≤ q from hq).eq_or_lt with e|hq
    · subst q; exact T.minimum_three_strict (plackett _) hqn hne
    by_contra! hmin
    have hx := T.linear_mass hqn hδ hd hmin (by
      intro I hI hi U hu
      have he := Nat.sub_le_sub_right hqn I.card
      rcases le_or_gt (q-I.card) 3 with h|h
      · exact U.small_completion he h
      have hlt : q-I.card < q := Nat.sub_lt (by omega) (card_pos.mpr hI)
      exact (ih (q-I.card) hlt U (by omega) he (linear_descend hi hqn hδ) hu).1)
    apply hmin.not_gt
    by_cases hw : ∀ i, (q:ℝ)*T.weights.w i ≤ 0.001
    · exact T.linear_small hq hqn hδ hd hx hne hw
    push Not at hw
    exact T.linear_heavy hq hqn hδ hd hx hw

theorem nonobtuse_linear_faces (hq : 2 ≤ q) (hqn : q ≤ n)
    (hδ : (q:ℝ)/((n:ℝ)+2) ≤ 0.000000000001) (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) :
    ∃ r, IsLeast (T.faceAngles q) r ∧ r ≤ benchmark hqn ∧ (r = benchmark hqn ↔ T.Regular) :=
  ⟨_,T.minimum_isLeast hqn,T.nonobtuse_linear_minimum hq hqn hδ hd⟩

theorem nonobtuse_linear : ∃ c : ℝ, 0 < c ∧ ∀ {d k : ℕ} (U : FacetSimplex d), 2 ≤ k →
    ∀ hkd : k ≤ d, (k:ℝ)/((d:ℝ)+2) ≤ c → (∀ i j, i ≠ j → U.dihedral i j ≤ π/2) →
      U.minimumAngle hkd ≤ benchmark hkd ∧ (U.minimumAngle hkd = benchmark hkd ↔ U.Regular) :=
  ⟨0.000000000001,by norm_num,fun {d k} U hk hkd hδ hd => U.nonobtuse_linear_minimum hk hkd hδ hd⟩

end PachSelection.FacetSimplex
