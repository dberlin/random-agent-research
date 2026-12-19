module
public import WindowLaw
public import TestPrice
public import EventLogTests
public import IntervalLaws

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology Classical

def conditionalTests (a b : ℝ) (d : ℝ≥0) : Set ℝ :=
  {z | ∃ g : Trace × Trace → ℝ, condOK (X := Trace) (reference d) g ∧ z = blockMean a b d g}

/-- The two tests together recover the barrier price, losing at most the
penalty for a starting height above the reserve. -/
theorem complementary_tests {a b : ℝ} (hab : a^2+b^2=1) :
    ∃ R : ℝ → ℝ, Tendsto R atTop (𝓝 (1/2)) ∧ ∀ᶠ u in atTop,
      ∃ x ∈ windowTests a b (duration u), ∃ y ∈ conditionalTests a b (duration u),
        R u ≤ x/u+y/u := by
  obtain ⟨C,hC,hprice⟩ := test_price
  refine ⟨_,test_recovery C,?_⟩
  filter_upwards [eventually_gt_atTop 0,hprice] with u hu hp
  let d := duration u
  have hd : 0 < d := duration_pos hu
  let E := {z | ceiling d (combine a b z) ≤ u}
  have he : MeasurableSet E :=
    measurableSet_le ((measurable_ceiling d).comp (measurable_combine a b)) measurable_const
  obtain ⟨f,g,hf,hg,hfg⟩ := event_tests (reference d) (reference d) he u hu
  refine ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,?_⟩
  have hlog : log (((reference d).prod (reference d)).real E + exp (-u)) ≤
      log C + log u - u/2 := by
    have h := log_le_log (add_pos_of_nonneg_of_pos measureReal_nonneg (exp_pos (-u)))
      ((add_le_add_left (reference_max hab hd u).le (exp (-u))).trans hp)
    rwa [log_mul (mul_pos hC hu).ne' (exp_pos _).ne',log_mul hC.ne' hu.ne',log_exp,
      ← sub_eq_add_neg] at h
  let μ := radialLaw a b d
  let : IsProbabilityMeasure μ := radial_probability hab hd
  let S : Set WindowSample := Prod.fst ⁻¹' Set.Ioi u
  have hs : MeasurableSet S := measurable_fst measurableSet_Ioi
  have hm : μ.real S = maxwell.real (Set.Ioi u) :=
    congrArg ENNReal.toReal ((maxwell_marginal hab hd).measure_preimage
      measurableSet_Ioi.nullMeasurableSet)
  have hfi : Integrable (fun z : WindowSample => f z.2.1) μ := by
    obtain ⟨K,hK⟩ := hf.2.1
    exact (integrable_const K).mono' (hf.1.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hK _)
  have hgi : Integrable (fun z : WindowSample => g z.2) μ := by
    obtain ⟨K,hK⟩ := hg.2.1
    exact (integrable_const K).mono' (hg.1.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hK _)
  have hi : (∫ z, (u/2 - (log C + log u)) - S.indicator (fun _ => u) z ∂μ) ≤
      ∫ z, f z.2.1 + g z.2 ∂μ := by
    refine integral_mono_ae ((integrable_const _).sub ((integrable_const _).indicator hs))
      (hfi.add hgi) ?_
    filter_upwards [radial_clear a b d] with z hz
    apply le_trans _ (hfg z.2)
    refine sub_le_sub (by linarith only [hlog]) ?_
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS]
      split <;> simp [hu.le]
    · have hzE : z.2 ∈ E := le_trans hz (le_of_not_gt hzS)
      rw [Set.indicator_of_notMem hzS,ite_eq_left hzE]
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator hs),
    integral_const,probReal_univ,one_smul,integral_indicator hs,setIntegral_const,hm,
    smul_eq_mul,integral_add hfi hgi] at hi
  rw [blockMean_integral,blockMean_integral,← add_div,le_div_iff₀ hu,sub_mul,sub_mul,
    div_mul_cancel₀ _ hu.ne']
  convert hi using 1
  ring

end
end CriticalOverlap
