module
public import LogBlock

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology Classical

private theorem map_trace_eq_wiener {X : WienerSample → Trace} (hm : Measurable X)
    (hB : IsPreBrownianReal (fun t ω => X ω t) WP) : WP.map X = wiener := by
  let e : Trace → ℝ≥0 → ℝ := fun x t => x t
  have he : Measurable e := Measurable.of_eval fun t => (continuous_eval_const t).measurable
  have hlim (Y : WienerSample → Trace) (hY : Measurable Y)
      (h : IsPreBrownianReal (fun t ω => Y ω t) WP) :
      IsProjectiveLimit ((WP.map Y).map e) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map he hY, Measure.map_map I.measurable_restrict (he.comp hY)]
    exact (h.hasLaw I).map_eq
  have heq : (WP.map X).map e = wiener.map e :=
    (hlim X hm hB).unique (hlim samplePath measurable_samplePath isPreBrownianReal_gluedWienerProcess)
  have hid : Measurable[MeasurableSpace.comap e inferInstance] (id : Trace → Trace) := by
    let : MeasurableSpace Trace := MeasurableSpace.comap e inferInstance
    exact ContinuousMap.measurable_iff_eval.mpr fun t =>
      (measurable_pi_apply t).comp (comap_measurable e)
  ext A hA
  have hA' : MeasurableSet[MeasurableSpace.comap e inferInstance] A := hid hA
  obtain ⟨S, hS, rfl⟩ := hA'
  rw [← Measure.map_apply he hS, heq, Measure.map_apply he hS]

theorem draw_preserving {s : ℝ≥0} (hs : 0 < s) (d : ℝ≥0) :
    MeasurePreserving (draw s d) WP (reference d) := by
  let X : WienerSample → Trace := fun ω =>
    ⟨fun t => (W (s + s * t) ω - W s ω) / √(s : ℝ), by
      have h := continuous_gluedWienerProcess ω
      exact ((h.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
        continuous_const).div_const _⟩
  have hm : Measurable X := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((measurable_gluedWienerProcess (s + s * t)).sub
      (measurable_gluedWienerProcess s)).div_const _
  have hB : IsPreBrownianReal (fun t ω => X ω t) WP := by
    refine ((isPreBrownianReal_gluedWienerProcess.shift s).smul hs.ne').congr fun t => ?_
    exact Eventually.of_forall fun ω => (div_eq_inv_mul _ _).symm
  refine ⟨measurable_draw s d, ?_⟩
  rw [reference, ← map_trace_eq_wiener hm hB, Measure.map_map (measurable_cut d) hm]
  rfl

theorem draw_independent {k : ℕ} (s : Fin k → ℝ≥0) (d : ℝ≥0) (hs : ∀ i, 0 < s i)
    (hsep : ∀ i j, i < j → s i + s i * d ≤ s j) :
    iIndepFun (fun i => draw (s i) d) WP := by
  rw [iIndepFun_iff]
  intro I A hA
  induction I using Finset.induction_on_max with
  | empty => simp
  | insert j I hlt ih =>
    have hj : j ∉ I := fun hj => (lt_irrefl j) (hlt j hj)
    have hI (i) (hi : i ∈ I) := hA i (Finset.mem_insert_of_mem hi)
    rw [Finset.set_biInter_insert, Finset.prod_insert hj, ← ih hI]
    apply (isPreBrownianReal_gluedWienerProcess.indepFun_shift (s j)).meas_inter
    · let future : WienerSample → ℝ≥0 → ℝ := fun ω t => W (s j + t) ω - W (s j) ω
      have hm : Measurable[MeasurableSpace.comap future inferInstance] (draw (s j) d) := by
        let : MeasurableSpace WienerSample := MeasurableSpace.comap future inferInstance
        exact ContinuousMap.measurable_iff_eval.mpr fun t =>
          ((measurable_pi_apply (s j * min d t)).comp (comap_measurable future)).div_const _
      exact hm.comap_le _ (hA j (Finset.mem_insert_self _ _))
    · refine I.measurableSet_biInter fun i hi => ?_
      let past : WienerSample → Set.Iic (s j) → ℝ := fun ω t => W t ω
      have htime := hsep i j (hlt i hi)
      have hstart : s i ≤ s j :=
        (le_add_of_nonneg_right (mul_nonneg (hs i).le zero_le)).trans htime
      have hend (t : ℝ≥0) : s i + s i * min d t ≤ s j :=
        (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left d t) (hs i).le) _).trans htime
      have hm : Measurable[MeasurableSpace.comap past inferInstance] (draw (s i) d) := by
        let : MeasurableSpace WienerSample := MeasurableSpace.comap past inferInstance
        refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
        exact (((measurable_pi_apply (⟨_, hend t⟩ : Set.Iic (s j))).comp
          (comap_measurable past)).sub ((measurable_pi_apply (⟨_, hstart⟩ : Set.Iic (s j))).comp
          (comap_measurable past))).div_const _
      exact hm.comap_le _ (hI i hi)

end
end CriticalOverlap
