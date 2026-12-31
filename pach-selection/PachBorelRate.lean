module

public import PachBorel

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Filter Topology Real Finset
open scoped ENNReal Classical
variable {k : ℕ} {c : ℝ}

/-- The uniform empirical law, allowing arbitrary overlaps between colors. -/
def empirical (X : Finset (PachPoint k)) : Measure (PachPoint k) :=
  (X.card : ℝ≥0∞)⁻¹ • Measure.count.restrict (X : Set (PachPoint k))

lemma empirical_probability {X : Finset (PachPoint k)} (hx : 0 < X.card) :
    IsProbabilityMeasure (empirical X) := by
  constructor
  rw [empirical,smul_apply,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    Measure.count_apply_finset,smul_eq_mul,ENNReal.inv_mul_cancel (by positivity) (by simp)]

lemma empirical_mass (X : Finset (PachPoint k)) {S : Set (PachPoint k)} (hs : MeasurableSet S) :
    (empirical X).real S = ((X.filter (· ∈ S)).card : ℝ) / X.card := by
  have h : S ∩ (X : Set (PachPoint k)) = (↑(X.filter (· ∈ S)) : Set (PachPoint k)) := by
    ext z
    simp [and_comm]
  rw [Measure.real,empirical,smul_apply,Measure.restrict_apply hs,h,Measure.count_apply_finset,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    div_eq_inv_mul]

/-- Closed Borel selections give finite selections at the very same fraction.
The chosen point is unchanged; only the supports of the laws are needed. -/
theorem MeasureGuarantees.finite (h : MeasureGuarantees k c) : Guarantees k c := by
  intro n hn X hX
  let μ (i : Fin (k+1)) := empirical (X i)
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => empirical_probability (by rw [hX]; exact hn)
  obtain ⟨S,p,hm,hp⟩ := h μ
  refine ⟨fun i => (X i).filter (· ∈ S i),p,fun i => ⟨filter_subset _ _,?_⟩,
    fun x hx => hp x fun i => (mem_filter.mp (hx i)).2⟩
  have h₁ := ENNReal.toReal_mono (measure_ne_top (μ i) (S i)) (hm i).2
  have h₂ : c ≤ (empirical (X i)).real (S i) := by
    rcases le_total c 0 with hc|hc
    · exact hc.trans measureReal_nonneg
    · rw [ENNReal.toReal_ofReal hc] at h₁
      exact h₁
  rw [empirical_mass _ (hm i).1.measurableSet,hX,le_div_iff₀ (by positivity)] at h₂
  exact h₂

/-- Supremum of the common retained fraction over guarantees valid for
all tuples of Borel probability laws, including purely atomic ones. -/
def measureSelectionConstant (k : ℕ) := sSup {c : ℝ | MeasureGuarantees k c}

lemma measureSelectionConstant_le (k : ℕ) : measureSelectionConstant k ≤ selectionConstant k := by
  apply Real.sSup_le _ (selectionConstant_mem k).1
  exact fun _ h => (MeasureGuarantees.finite h).le_selectionConstant

lemma MeasureGuarantees.le_constant (h : MeasureGuarantees k c) : c ≤ measureSelectionConstant k :=
  le_csSup (s := {a : ℝ | MeasureGuarantees k a})
    ⟨1,fun _ ha => (MeasureGuarantees.finite ha).le_one⟩ h

theorem measureSelectionConstant_lower : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    exp (-(A * ((k:ℝ)+1)^(1-(1:ℝ)/16000000000))) / ((k.factorial:ℝ)*ballKappa (k+1)) ≤
      measureSelectionConstant k := by
  obtain ⟨A,hA,h⟩ := eventually_measure_guarantees
  exact ⟨A,hA,h.mono (fun _ hk => hk.le_constant)⟩

theorem measureSelectionConstant_log_rate : ∃ C : ℝ, ∀ᶠ k : ℕ in atTop,
    |log (measureSelectionConstant k) - (k:ℝ)/2 * log (exp 1/(2*π*k))| ≤
      C*(k:ℝ)^(1-(1:ℝ)/16000000000) := by
  obtain ⟨A,hA,h⟩ := measureSelectionConstant_lower
  exact log_rate_of_selection_bounds (by norm_num) hA h
    ((eventually_gt_atTop 0).mono (fun k hk => (measureSelectionConstant_le k).trans
      (selectionConstant_upper hk)))

/-- The worst case over arbitrary Borel laws has the same sharp base as
Pach's finite selection constant. -/
theorem measureSelectionConstant_limit :
    Tendsto (fun k : ℕ => √(k:ℝ)*measureSelectionConstant k ^ (1/(k:ℝ)))
      atTop (𝓝 (√(exp 1/(2*π)))) := by
  obtain ⟨A,hA,h⟩ := measureSelectionConstant_lower
  exact limit_of_selection_bounds (ν := (1:ℝ)/16000000000) (by norm_num) (by norm_num) hA h
    ((eventually_gt_atTop 0).mono (fun k hk => (measureSelectionConstant_le k).trans
      (selectionConstant_upper hk)))

end PachSelection
