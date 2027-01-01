module

public import FaceSchurLower
public import FaceTiltTests

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Finset Orthant
variable {n q : ℕ} (T : FacetSimplex n)

lemma log_gap_sub {r : ℕ} (hr : r ≤ q) (hq : 4 ≤ q-r) (hqn : q ≤ n)
    (hs : 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ (n:ℝ)+2-q) :
    10000000000*((q-r:ℕ):ℝ)*(1+log ((q-r:ℕ):ℝ)) ≤ ((n-r:ℕ):ℝ)+2-((q-r:ℕ):ℝ) := by
  have h₁ : (1:ℝ) ≤ ((q-r:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ q-r by omega)
  have h₂ : ((q-r:ℕ):ℝ) ≤ q := by exact_mod_cast Nat.sub_le q r
  have he : ((n-r:ℕ):ℝ)+2-((q-r:ℕ):ℝ) = (n:ℝ)+2-q := by
    rw [Nat.cast_sub (hr.trans hqn),Nat.cast_sub hr]; ring
  rw [he]
  refine le_trans ?_ hs
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by norm_num))
    (add_le_add le_rfl (Real.log_le_log (zero_lt_one.trans_le h₁) h₂))
    (add_nonneg zero_le_one (log_nonneg h₁)) (by positivity)

/-- All nonobtuse simplices in the explicit logarithmic range. The gap
`n+2-q` is invariant under Schur projection, including at the last step. -/
theorem nonobtuse_logarithmic_minimum (hq : 4 ≤ q) (hqn : q ≤ n)
    (hs : 10000000000*(q:ℝ)*(1+log (q:ℝ)) ≤ (n:ℝ)+2-q)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  induction q using Nat.strong_induction_on generalizing n with
  | ind q ih =>
    refine T.logarithmic_of_lower hq hqn hs hd ?_
    intro hmin I hi
    rcases eq_empty_or_nonempty I with h|h
    · subst I
      have he : ratio (∅ : Finset (Fin (n+2))) T.weights.covariance =
          ratio ∅ (diag T.weights.covariance) := by
        rw [ratio,ratio]
        exact congrArg ((2:ℝ)^(∅ : Finset (Fin (n+2))).card * ·)
          (probability_reindex (Equiv.refl _) (by intro i; exact (notMem_empty _ i.property).elim))
      rw [he,ratio_diag _ _ (by simp),card_empty,Nat.cast_zero,mul_zero,exp_zero]
    refine T.completion_ratio hqn hd hmin I hi ?_
    intro U hu
    rcases le_or_gt (q-I.card) 3 with h₀|h₀
    · exact U.small_completion _ h₀
    have hlt : q-I.card < q := Nat.sub_lt (by omega) (card_pos.mpr h)
    exact (ih (q-I.card) hlt U h₀ (Nat.sub_le_sub_right hqn I.card) (log_gap_sub hi h₀ hqn hs) hu).1

end PachSelection.FacetSimplex
