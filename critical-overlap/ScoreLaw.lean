module
public import GridLaw

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped Classical

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

instance scoreLaw_prob : IsProbabilityMeasure p.scoreLaw where
  measure_univ := by
    simp only [scoreLaw, _root_.sum_apply, _root_.smul_apply, Measure.dirac_apply_of_mem
      (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => p.nonneg a), p.norm, ENNReal.ofReal_one]

lemma integral_atoms {ι β : Type} [Fintype ι] [MeasurableSpace β]
    [MeasurableSingletonClass β] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (y : ι → β) (f : β → ℝ) :
    (∫ x, f x ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (y i))) =
      ∑ i, w i * f (y i) := by
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem scoreLaw_standard :
    (∃ B : ℝ, 1 ≤ B ∧ ∀ᵐ x ∂p.scoreLaw, |x| ≤ B) ∧
    (∫ x, x ∂p.scoreLaw) = 0 ∧ (∫ x, x ^ 2 ∂p.scoreLaw) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · let b := fun a => |-p.z a / p.sigma|
    refine ⟨1 + ∑ a, b a, le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    rw [scoreLaw, ae_finsetSum_measure_iff]
    intro a ha
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff (by measurability)]
    exact (single_le_sum (f := b) (fun _ _ => abs_nonneg _) ha).trans
      (le_add_of_nonneg_left zero_le_one)
  · rw [scoreLaw, integral_atoms p.w p.nonneg]
    simp only [← mul_div_assoc, mul_neg, ← sum_div, sum_neg_distrib, p.centered, neg_zero, zero_div]
  · rw [scoreLaw, integral_atoms p.w p.nonneg]
    simp only [div_pow, neg_sq, ← mul_div_assoc, ← sum_div, sigma, sq_sqrt p.spread.le]
    exact div_self p.spread.ne'

lemma scoreLaw_pi (n : ℕ) :
    (Measure.pi fun _ : Fin n => p.scoreLaw) =
      ∑ x : Fin n → α, ENNReal.ofReal (∏ i, p.w (x i)) •
        Measure.dirac (fun i => -p.z (x i) / p.sigma) := by
  apply Measure.pi_eq
  intro s _
  simp only [scoreLaw, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply,
    Set.indicator, Pi.one_apply, Set.mem_univ_pi]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, Fintype.prod_boole, ENNReal.ofReal_prod_of_nonneg (fun _ _ => p.nonneg _)]
  split_ifs <;> rfl

theorem survive_grid (n : ℕ) (h : ℝ) :
    p.survive n h = gridLaw p.scoreLaw n (h / p.sigma) := by
  rw [gridLaw, p.scoreLaw_pi, ← integral_indicator_one (measurableSet_grid _ _),
    integral_atoms _ (fun x => prod_nonneg fun _ _ => p.nonneg (x _))]
  unfold survive avg
  refine sum_congr rfl fun x _ => congrArg (_ * ·) ?_
  have hg : (fun i => -p.z (x i) / p.sigma) ∈ grid n (h / p.sigma) ↔ p.above n h x := by
    refine forall_congr' fun j => ?_
    rw [prefixSum, ← sum_div, sum_neg_distrib, div_le_div_iff_of_pos_right p.sigma_pos]
    exact neg_le_iff_add_nonneg
  simp only [Set.indicator, Pi.one_apply, hg, alive]

end Walk
end
end CriticalOverlap
