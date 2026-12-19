module
public import ChannelIdentity

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology Classical

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

private lemma bounded_int (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) : Integrable g μ := by
  apply (integrable_const C).mono' hg.aestronglyMeasurable
  exact Eventually.of_forall fun x => by simpa using hb x

private lemma exp_int (μ : Measure X) [IsProbabilityMeasure μ] {g : X → ℝ}
    (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) : Integrable (fun x => exp (g x)) μ := by
  apply bounded_int μ hg.exp (C := exp C)
  intro x
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (hb x))

private lemma tangent {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    a * b ≤ a * log a + exp b - a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, (exp_pos b).le]
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (b - log a)) h.le
  rw [exp_sub, exp_log h, div_mul_cancel₀ _ h.ne'] at ht
  linarith

theorem entropy_test (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hf : DensityControl μ f) (hn : ∫ x, f x ∂μ = 1) (g : X → ℝ) (hg : Measurable g)
    (hb : ∃ C, ∀ x, |g x| ≤ C) (he : ∫ x, exp (g x) ∂μ ≤ 1) :
    (∫ x, f x * g x ∂μ) ≤ densityEntropy μ f := by
  obtain ⟨C, hb⟩ := hb
  have hi : Integrable (fun x => f x * log (f x)) μ := by
    apply (hf.second.add (integrable_const (1 : ℝ))).mono'
      (hf.first.aestronglyMeasurable.mul
        (Real.measurable_log.comp_aemeasurable hf.first.aemeasurable).aestronglyMeasurable)
    filter_upwards [hf.nonneg] with x hx
    simp only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply, Pi.add_apply, abs_le]
    constructor
    · have ht := tangent hx 0
      rw [exp_zero] at ht
      nlinarith [sq_nonneg (f x)]
    · rcases hx.eq_or_lt with h | h
      · simp [← h]
      nlinarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos h) hx]
  have hj : Integrable (fun x => f x * g x) μ := by
    apply (hf.first.abs.mul_const C).mono' (hf.first.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)
  have hk := exp_int μ hg hb
  have ht := integral_mono_ae hj ((hi.add hk).sub hf.first)
    (hf.nonneg.mono fun x hx => tangent hx (g x))
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hi.add hk) hf.first, hn] at ht
  simp only [Pi.add_apply, integral_add hi hk] at ht
  unfold densityEntropy
  linarith

variable (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (X × Y)}

omit [IsProbabilityMeasure ν] in
private lemma slice_eq (he : MeasurableSet E) (g : X × Y → ℝ) (x : X) :
    (∫ y, E.indicator g (x,y) ∂ν) = ∫ y in {y | (x,y) ∈ E}, g (x,y) ∂ν := by
  rw [← integral_indicator (show MeasurableSet {y | (x,y) ∈ E} from measurable_prodMk_left he)]
  apply integral_congr_ae
  filter_upwards with y
  simp [Set.indicator]

theorem first_test (he : MeasurableSet E) (hp : 0 < (μ.prod ν).real E)
    (g : X → ℝ) (hg : Measurable g) (hb : ∃ C, ∀ x, |g x| ≤ C)
    (hm : ∫ x, exp (g x) ∂μ ≤ 1) :
    (∫ z in E, g z.1 ∂μ.prod ν) / (μ.prod ν).real E ≤
      densityEntropy μ (fun x => chance ν E x / (μ.prod ν).real E) := by
  have hn : (∫ x, chance ν E x / (μ.prod ν).real E ∂μ) = 1 := by
    rw [integral_div, div_eq_iff hp.ne', one_mul, Measure.real, Measure.prod_apply he]
    exact integral_toReal (measurable_measure_prodMk_left (ν := ν) he).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)
  refine le_trans (le_of_eq ?_) (entropy_test μ (chance_density μ ν he hp) hn g hg hb hm)
  obtain ⟨C, hb⟩ := hb
  have hi : Integrable (fun z : X × Y => g z.1) (μ.prod ν) :=
    bounded_int _ (hg.comp measurable_fst) (C := C) fun z => hb z.1
  rw [← integral_indicator he, integral_prod _ (hi.indicator he), ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [slice_eq ν he, setIntegral_const, smul_eq_mul, chance, div_mul_eq_mul_div]

private lemma slice_bound {s : Set Y} (g : Y → ℝ) (hg : Measurable g)
    {C : ℝ} (hb : ∀ y, |g y| ≤ C) (hm : ∫ y, exp (g y) ∂ν ≤ 1) :
    (∫ y in s, g y ∂ν) ≤ cost (ν.real s) := by
  rcases (show 0 ≤ ν.real s from measureReal_nonneg).eq_or_lt with h | h
  · have hz : ν s = 0 := (measureReal_eq_zero_iff (measure_ne_top ν s)).mp h.symm
    simp [hz, cost, ← h]
  have hi := exp_int ν hg hb
  have ht := integral_mono ((bounded_int ν hg hb).integrableOn (s := s))
    ((hi.integrableOn.const_mul (ν.real s)).sub (integrable_const (log (ν.real s) + 1)))
    (fun y => by
      have hl := add_one_le_exp (log (ν.real s) + g y)
      rw [exp_add, exp_log h] at hl
      simp only [Pi.sub_apply]
      linarith)
  simp only [Pi.sub_apply] at ht
  rw [integral_sub (hi.integrableOn.const_mul _) (integrable_const _), integral_const_mul,
    setIntegral_const, smul_eq_mul] at ht
  have hj := setIntegral_le_integral hi (Eventually.of_forall fun y => (exp_pos (g y)).le) (s := s)
  unfold cost
  linarith [mul_le_mul_of_nonneg_left (hj.trans hm) h.le]

theorem conditional_test (he : MeasurableSet E) (hp : 0 < (μ.prod ν).real E)
    (g : X × Y → ℝ) (hg : Measurable g) (hb : ∃ C, ∀ z, |g z| ≤ C)
    (hm : ∀ x, ∫ y, exp (g (x,y)) ∂ν ≤ 1) :
    (∫ z in E, g z ∂μ.prod ν) / (μ.prod ν).real E ≤ channelCost μ ν E / (μ.prod ν).real E := by
  obtain ⟨C, hb⟩ := hb
  have hi := (bounded_int (μ.prod ν) hg hb).indicator he
  have hc : Measurable (chance ν E) :=
    (measurable_measure_prodMk_left (ν := ν) he).ennreal_toReal
  have hj : Integrable (fun x => cost (chance ν E x)) μ := by
    apply bounded_int μ (hc.mul hc.log.neg) (C := 1)
    intro x
    change |cost (chance ν E x)| ≤ 1
    rw [cost, mul_neg, abs_neg, mul_comm]
    rcases (show 0 ≤ chance ν E x from measureReal_nonneg).eq_or_lt with hx | hx
    · simp [← hx]
    exact (abs_log_mul_self_lt _ hx measureReal_le_one).le
  apply div_le_div_of_nonneg_right _ hp.le
  rw [← integral_indicator he, integral_prod _ hi]
  apply integral_mono hi.integral_prod_left hj
  intro x
  simp only [slice_eq ν he]
  exact slice_bound ν (fun y => g (x,y)) (hg.comp measurable_prodMk_left)
    (C := C) (fun y => hb (x,y)) (hm x)

end
end CriticalOverlap
