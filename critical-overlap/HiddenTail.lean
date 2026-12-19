module
public import BesselIncrements
public import Orthogonal

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal ENNReal Topology Classical

theorem hidden_tail {a b : ℝ} (hab : a^2+b^2=1) (ha : 0 < a) (hb : 0 < b)
    {d : ℝ≥0} (hd : 0 < d) (x y : ℝ) :
    (radialLaw a b d).real {z | b*x + a*y < z.2.2 d} ≤
      maxwell.real (Set.Ioi x) + (reference d).real {v | y < v d} := by
  have := radial_probability hab hd
  have hr := rotated_window (orthogonal hab d)
  have : IsProbabilityMeasure (besselWindow d) := by
    have h := hr.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ, measure_univ, ← Set.univ_prod_univ, Measure.prod_prod,
      measure_univ (μ := reference d), mul_one] at h
    exact ⟨h.symm⟩
  have hR : MeasurePreserving (fun z : WindowSample => combine (-b) a z.2)
      (radialLaw a b d) (reference d) := measurePreserving_snd.comp hr
  have hy : MeasurableSet {v : Trace | y < v d} :=
    measurableSet_lt measurable_const (continuous_eval_const d).measurable
  unfold Measure.real
  rw [← (maxwell_marginal hab hd).measure_preimage (measurableSet_Ioi.nullMeasurableSet),
    ← hR.measure_preimage hy.nullMeasurableSet]
  refine le_trans ?_ (measureReal_union_le _ _)
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [radial_clear a b d] with z hz ht
  change x < z.1 ∨ y < combine (-b) a z.2 d
  by_contra! hn
  have hB : combine a b z.2 d ≤ z.1 := sub_nonneg.mp (gap_nonneg hz)
  have he : z.2.2 d = b * combine a b z.2 d + a * combine (-b) a z.2 d := by
    change z.2.2 d = b * (a * z.2.1 d + b * z.2.2 d) + a * (-b * z.2.1 d + a * z.2.2 d)
    linear_combination -z.2.2 d * hab
  exact ht.not_ge (he.le.trans (add_le_add (mul_le_mul_of_nonneg_left (hB.trans hn.1) hb.le)
    (mul_le_mul_of_nonneg_left hn.2 ha.le)))

end
end CriticalOverlap
