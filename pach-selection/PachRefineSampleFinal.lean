module

public import PachRefineSampleEndpoint
public import PachRefineStable
public import PachRefineMomentComparison
public import PachUnequalSelection

/-! The quantitative refinement for the original selection constants.
The same fraction works for weighted lists, unequal finite classes
(including strict containment for independent inputs) and Borel laws. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Filter Real Asymptotics

private lemma centers : centerTheorem := by
  intro d Ω _ X p hd hu hp hs r hr hr'
  exact stable_centers X p hd hu hp hs hr hr'

private lemma comparisons : comparisonTheorem := by
  intro e he small
  exact comparison_eventually.{0} e he small

theorem quantitative_rates (ε : ℝ) (hε : 0 < ε) :
    (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
      let α := exp (-(A*((k:ℝ)+1)^(14/15+ε))) / ((k.factorial:ℝ)*ballKappa (k+1))
      WeightedGuarantees k α ∧ Guarantees k α ∧ MeasureGuarantees k α) ∧
    (∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |log (selectionConstant k) - (k:ℝ)/2*log (exp 1/(2*π*k))| ≤ C*(k:ℝ)^(14/15+ε)) ∧
    (∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |log (measureSelectionConstant k) - (k:ℝ)/2*log (exp 1/(2*π*k))| ≤ C*(k:ℝ)^(14/15+ε)) :=
  sample_rates centers comparisons hε

theorem quantitative_rays (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
      WeightedRays k (exp (-(A*((k:ℝ)+1)^(14/15+ε))) / ((k.factorial:ℝ)*ballKappa (k+1))) :=
  sample_rays centers comparisons hε

theorem quantitative_selection (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
      let α := exp (-(A*((k:ℝ)+1)^(14/15+ε))) / ((k.factorial:ℝ)*ballKappa (k+1))
      WeightedSelection k α ∧ FiniteSelection k α ∧ MeasureGuarantees k α ∧
        α ≤ selectionConstant k ∧ α ≤ measureSelectionConstant k := by
  obtain ⟨A,ha,h⟩ := quantitative_rays ε hε
  refine ⟨A,ha,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨weighted,finite,borel,lower⟩ := hk.all_classes (retained_pos A ε k)
  exact ⟨weighted,finite,borel,lower,borel.le_constant⟩

theorem selectionConstant_log_error (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |log (selectionConstant k) - (k:ℝ)/2*log (exp 1/(2*π*k))| ≤ C*(k:ℝ)^(14/15+ε) :=
  (quantitative_rates ε hε).2.1

theorem measureSelectionConstant_log_error (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
      |log (measureSelectionConstant k) - (k:ℝ)/2*log (exp 1/(2*π*k))| ≤ C*(k:ℝ)^(14/15+ε) :=
  (quantitative_rates ε hε).2.2

theorem selectionConstant_log_asymptotic (ε : ℝ) (hε : 0 < ε) :
    (fun k : ℕ => log (selectionConstant k) - (k:ℝ)/2*log (exp 1/(2*π*k)))
      =O[atTop] (fun k : ℕ => (k:ℝ)^(14/15+ε)) := by
  obtain ⟨C,h⟩ := selectionConstant_log_error ε hε
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [h] with k hk
  simpa only [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (k:ℝ)^(14/15+ε) by positivity)] using hk

#check quantitative_rates
#print axioms quantitative_rates
#check quantitative_rays
#print axioms quantitative_rays
#check quantitative_selection
#print axioms quantitative_selection
#check selectionConstant_log_error
#print axioms selectionConstant_log_error
#check measureSelectionConstant_log_error
#print axioms measureSelectionConstant_log_error
#check selectionConstant_log_asymptotic
#print axioms selectionConstant_log_asymptotic

end PachSelection.Refine
