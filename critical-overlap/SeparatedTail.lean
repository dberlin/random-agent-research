module
public import WindowLaw
public import IntervalLaws
public import TestPrice

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

private lemma endpoint_tail {d : ℝ≥0} {y : ℝ} (hy : 0 < y) (hd : y^2 = (d : ℝ)) (c : ℝ) :
    (reference d).real {v | y*c < v d} = (gaussianReal 0 1).real (Set.Ioi c) := by
  have hw : IsPreBrownianReal W WP := isPreBrownianReal_gluedWienerProcess
  have hv : NNReal.mk (y^2) (sq_nonneg _) = d := NNReal.eq hd
  have hm := gaussianReal_map_const_mul (μ := 0) (v := 1) y
  rw [mul_zero, mul_one, hv] at hm
  have hs : MeasurableSet {v : Trace | y*c < v d} :=
    measurableSet_lt measurable_const (ContinuousMap.measurable_eval d)
  have he : (cut d ∘ samplePath) ⁻¹' {v | y*c < v d} = W d ⁻¹' Set.Ioi (y*c) := by
    ext z
    change y*c < W (min d d) z ↔ y*c < W d z
    rw [min_self]
  rw [Measure.real, ← (ref_preserving d).measure_preimage hs.nullMeasurableSet, he]
  change (WP {z | y*c < W d z}).toReal = _
  rw [(hw.hasLaw_eval d).measure_eq measurableSet_Ioi, ← hm]
  change ((gaussianReal 0 1).map (y * ·) (Set.Ioi (y*c))).toReal = _
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have hp : (y * ·) ⁻¹' Set.Ioi (y*c) = Set.Ioi c := by
    ext z
    exact mul_lt_mul_iff_right₀ hy
  exact congrArg (fun s => (gaussianReal 0 1).real s) hp

theorem separated_tail {a b : ℝ} (ha' : a < 1) (hb : 0 < b) :
    ∃ u : ℝ, 0 < u ∧ ∃ x y : ℝ, maxwell.real (Set.Ioi x) +
      (reference (duration u)).real {v | y < v (duration u)} <
      (reference (duration u)).real {v | b*x + a*y < v (duration u)} := by
  let c := (1+a)/2
  have hc : c < 1 := by unfold c; linarith
  have gap : 0 < (gaussianReal 0 1).real (Set.Ioi c) - (gaussianReal 0 1).real (Set.Ioi 1) := by
    rw [← measureReal_sdiff (Set.Ioi_subset_Ioi hc.le) measurableSet_Ioi, Set.Ioi_sdiff_Ioi]
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro h
    have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
    rw [Real.volume_Ioc] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne' hv
  have ht := maxwell_tail
  obtain ⟨x,hx,h⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds gap))).exists
  let y := 2*b*x/(1-a)
  have hy : 0 < y := div_pos (by positivity) (sub_pos.mpr ha')
  let u := log (1+y^2)
  have hu : 0 < u := log_pos (by nlinarith)
  have hd : y^2 = (duration u : ℝ) := by
    unfold duration u
    rw [exp_log (by positivity), add_sub_cancel_left, Real.coe_toNNReal _ (sq_nonneg _)]
  have he : b*x+a*y = y*c := by
    unfold y c
    field_simp [sub_pos.mpr ha']
    ring
  refine ⟨u,hu,x,y,?_⟩
  have h1 := endpoint_tail hy hd 1
  rw [mul_one] at h1
  rw [he, h1, endpoint_tail hy hd c]
  exact lt_sub_iff_add_lt.mp h

end
end CriticalOverlap
