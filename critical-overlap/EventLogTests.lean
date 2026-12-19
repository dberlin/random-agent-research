module
public import IncrementEntropy
public import ChannelIdentity

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

private lemma smoothed_exp_integral (μ : Measure X) [IsProbabilityMeasure μ]
    {a : X → ℝ} {b δ : ℝ} (hδ : 0 < δ) (hm : Measurable a)
    (ha : ∀ x, a x ∈ Set.Icc (0 : ℝ) 1) (hb : 0 ≤ b) (hi : ∫ x, a x ∂μ = b) :
    (∫ x, exp (log ((a x + δ) / (b + δ))) ∂μ) ≤ 1 := by
  have hpos := add_pos_of_nonneg_of_pos hb hδ
  have hr (x : X) := div_pos (add_pos_of_nonneg_of_pos (ha x).1 hδ) hpos
  have hint : Integrable a μ := by
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha x).1]
    exact (ha x).2
  simp_rw [fun x => exp_log (hr x)]
  rw [integral_div, integral_add hint (integrable_const _), hi, integral_const,
    probReal_univ, one_smul, div_self hpos.ne']

theorem event_tests (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {E : Set (X × Y)} (he : MeasurableSet E) (u : ℝ) (hu : 0 < u) :
    ∃ (f : X → ℝ) (g : X × Y → ℝ), testOK μ f ∧ condOK ν g ∧ ∀ z,
      -log ((μ.prod ν).real E + exp (-u)) - (if z ∈ E then 0 else u) ≤ f z.1 + g z := by
  let δ := exp (-u)
  let p := (μ.prod ν).real E
  let I : X × Y → ℝ := E.indicator (fun _ => 1)
  have hδ : 0 < δ := exp_pos _
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hc (x : X) : chance ν E x ∈ Set.Icc (0 : ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hI (z) : I z ∈ Set.Icc (0 : ℝ) 1 := by
    by_cases hz : z ∈ E <;> simp [I, hz]
  have hm : Measurable (chance ν E) :=
    (measurable_measure_prodMk_left (ν := ν) he).ennreal_toReal
  have hIm : Measurable I := measurable_const.indicator he
  have hpos {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) := add_pos_of_nonneg_of_pos ha.1 hδ
  have hb {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
      |log ((a + δ) / (b + δ))| ≤ log 2 + u := by
    have bounds {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        -u ≤ log (t + δ) ∧ log (t + δ) ≤ log 2 := by
      have hle : δ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hu.le)
      constructor
      · exact (log_exp (-u)).symm.le.trans (log_le_log hδ (le_add_of_nonneg_left ht.1))
      · exact log_le_log (hpos ht) (by linarith only [ht.2, hle])
    rw [log_div (hpos ha).ne' (hpos hb).ne', abs_le]
    constructor <;> linarith only [(bounds ha).1, (bounds ha).2, (bounds hb).1, (bounds hb).2]
  refine ⟨fun x => log ((chance ν E x + δ) / (p + δ)),
    fun z => log ((I z + δ) / (chance ν E z.1 + δ)),
    ⟨((hm.add measurable_const).div_const _).log, ⟨_, fun x => hb (hc x) hp⟩, ?_⟩,
    ⟨((hIm.add measurable_const).div ((hm.comp measurable_fst).add measurable_const)).log,
      ⟨_, fun z => hb (hI z) (hc z.1)⟩, fun x => ?_⟩, fun z => ?_⟩
  · apply smoothed_exp_integral μ hδ hm hc hp.1
    unfold p
    rw [Measure.real, Measure.prod_apply he]
    exact integral_toReal (measurable_measure_prodMk_left (ν := ν) he).aemeasurable
      (Eventually.of_forall fun _ => measure_lt_top _ _)
  · apply smoothed_exp_integral ν hδ (hIm.comp measurable_prodMk_left) (fun y => hI (x,y)) (hc x).1
    exact integral_indicator_one (μ := ν) (show MeasurableSet {y | (x,y) ∈ E} from
      measurable_prodMk_left he)
  · dsimp only
    rw [log_div (hpos (hc z.1)).ne' (hpos hp).ne', log_div (hpos (hI z)).ne' (hpos (hc z.1)).ne']
    change -log (p + δ) - _ ≤ _
    by_cases hz : z ∈ E
    · simp only [I, Set.indicator_of_mem hz, ite_eq_left hz]
      linarith only [log_nonneg (le_add_of_nonneg_right hδ.le : 1 ≤ 1 + δ)]
    · simp only [I, Set.indicator_of_notMem hz, ite_eq_right hz, zero_add, δ, log_exp]
      exact le_of_eq (by ring)

end
end CriticalOverlap
