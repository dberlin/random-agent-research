module
public import MaskChannel
public import DensityTransfer

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology Classical

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (X × Y)}

theorem chance_density (he : MeasurableSet E) (hp : 0 < (μ.prod ν).real E) :
    DensityControl μ (fun x => chance ν E x / (μ.prod ν).real E) := by
  let p := (μ.prod ν).real E
  have hm : Measurable (fun x => chance ν E x / p) :=
    (measurable_measure_prodMk_left (ν := ν) he).ennreal_toReal.div_const p
  have hn (x : X) : 0 ≤ chance ν E x / p := div_nonneg measureReal_nonneg hp.le
  have hb (x : X) : chance ν E x / p ≤ 1 / p :=
    div_le_div_of_nonneg_right measureReal_le_one hp.le
  refine ⟨Filter.Eventually.of_forall hn, ?_, ?_⟩
  · refine (integrable_const (1 / p)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact hb x
  · refine (integrable_const ((1 / p)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hn x) (hb x) 2

theorem channel_identity (he : MeasurableSet E) (hp : 0 < (μ.prod ν).real E) :
    channelCost μ ν E / (μ.prod ν).real E = -log ((μ.prod ν).real E) -
      densityEntropy μ (fun x => chance ν E x / (μ.prod ν).real E) := by
  let p := (μ.prod ν).real E
  have hm : Measurable (chance ν E) :=
    (measurable_measure_prodMk_left (ν := ν) he).ennreal_toReal
  have hi : Integrable (fun x => cost (chance ν E x)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (hm.mul hm.log.neg).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, cost, mul_neg, abs_neg, mul_comm]
    rcases (show 0 ≤ chance ν E x from measureReal_nonneg).eq_or_lt with hx | hx
    · simp [← hx]
    exact (abs_log_mul_self_lt _ hx measureReal_le_one).le
  have hprod : (∫ x, chance ν E x ∂μ) = p := by
    unfold p
    rw [Measure.real, Measure.prod_apply he]
    exact integral_toReal (measurable_measure_prodMk_left (ν := ν) he).aemeasurable
      (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)
  have hd := (chance_density μ ν he hp).first
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, densityEntropy]
  calc
    _ = ∫ x, chance ν E x / p * -log p - cost (chance ν E x) / p ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : chance ν E x = 0
      · simp [hx, cost]
      rw [log_div hx hp.ne', cost]
      unfold p
      ring
    _ = _ := by
      rw [integral_sub (hd.mul_const _) (hi.div_const p), integral_mul_const,
        integral_div, integral_div, hprod, div_self hp.ne', one_mul, channelCost]

end
end CriticalOverlap
