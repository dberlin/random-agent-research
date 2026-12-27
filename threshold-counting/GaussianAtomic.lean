module

public import GaussianPolynomial

@[expose] public section

namespace ThresholdCounting
open MeasureTheory Finset
open scoped Classical

/-- A finite rational one-dimensional law. Duplicate locations and zero
weights are allowed. -/
structure Grid (n : ℕ) where
  point : Fin n → ℚ
  weight : Fin n → ℚ
  nonneg : ∀ j, 0 ≤ weight j
  mass : ∑ j, weight j = 1

namespace Grid
variable {n : ℕ} (g : Grid n)

noncomputable def law : Measure ℝ :=
  ∑ j, ENNReal.ofReal (g.weight j) • Measure.dirac (g.point j : ℝ)

lemma law_apply (s : Set ℝ) :
    g.law s = ∑ j, if (g.point j : ℝ) ∈ s then ENNReal.ofReal (g.weight j) else 0 := by
  classical
  simp [law,sum_apply,Measure.dirac_apply,Set.indicator]

instance : IsProbabilityMeasure g.law where
  measure_univ := by
    rw [law_apply]; simp only [Set.mem_univ,ite_true]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => Rat.cast_nonneg.mpr (g.nonneg i)),
      ← Rat.cast_sum,g.mass]; simp

variable {I : Type} [Fintype I] [DecidableEq I]

def weights (_ : I) := g.weight

noncomputable def lift (x : I → Fin n) : I → ℝ := fun i => g.point (x i)

omit [DecidableEq I] in
lemma mass_nonneg (x : I → Fin n) : 0 ≤ (wordMass g.weights x : ℝ) :=
  Rat.cast_nonneg.mpr (prod_nonneg fun _ _ => g.nonneg _)

/-- Expand independent atomic measures directly. No injectivity of the grid
map, rank order of its points or positivity of every atom is needed. -/
lemma law_pi : Measure.pi (fun _ : I => g.law) =
    ∑ x : I → Fin n, ENNReal.ofReal (wordMass g.weights x) • Measure.dirac (g.lift x) := by
  classical
  apply Measure.pi_eq
  intro s _
  simp only [sum_apply,smul_apply,smul_eq_mul,Measure.dirac_apply,Set.indicator,law_apply]
  rw [prod_univ_sum,Fintype.piFinset_univ]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : ∀ i, (g.point (x i) : ℝ) ∈ s i
  · have e : g.lift x ∈ Set.univ.pi s := fun i _ => hx i
    simp only [e,ite_true,Pi.one_apply,mul_one,hx,wordMass,weights,Rat.cast_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => Rat.cast_nonneg.mpr (g.nonneg (x i))
  · have e : g.lift x ∉ Set.univ.pi s := fun h => hx fun i => h i (Set.mem_univ i)
    push Not at hx
    obtain ⟨i,hi⟩ := hx
    rw [ite_eq_right e,mul_zero]
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

lemma expectation (F : (I → ℝ) → ℝ) :
    (∫ x, F x ∂Measure.pi (fun _ => g.law)) =
    ∑ x : I → Fin n, (wordMass g.weights x : ℝ) * F (g.lift x) := by
  rw [law_pi,integral_finsetSum_measure]
  · exact sum_congr rfl fun x _ => by
      rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (g.mass_nonneg x),smul_eq_mul]
  · intro x _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

lemma expectation_event (F : (I → ℝ) → ℝ) (accept : (I → Fin n) → Bool)
    (h : ∀ x, F (g.lift x) = if accept x then 1 else 0) :
    (∫ x, F x ∂Measure.pi (fun _ => g.law)) = (eventMass g.weights accept : ℝ) := by
  rw [expectation,eventMass,Rat.cast_sum]
  exact sum_congr rfl fun x _ => by rw [h]; cases accept x <;> simp

end Grid
end ThresholdCounting
