module
public import LogBlock

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology Classical

def early (s : ℝ≥0) (x : WienerSample) : Trace :=
  ⟨fun t => W (s * min 1 t) x / √(s:ℝ),
    ((continuous_gluedWienerProcess x).comp (by fun_prop)).div_const _⟩

def late (r : ℝ≥0) (x : WienerSample) : Trace :=
  ⟨fun t => W (r+t) x - W r x,
    ((continuous_gluedWienerProcess x).comp (by fun_prop)).sub continuous_const⟩

lemma measurable_early (s : ℝ≥0) : Measurable (early s) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => (measurable_gluedWienerProcess _).div_const _

lemma measurable_late (r : ℝ≥0) : Measurable (late r) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    (measurable_gluedWienerProcess _).sub (measurable_gluedWienerProcess _)

private lemma preserving_of_preBrownian {X : WienerSample → Trace} (hm : Measurable X)
    (hX : IsPreBrownianReal (fun t x => X x t) WP) : MeasurePreserving X WP wiener := by
  refine ⟨hm, Measure.eq_of_forall_finset_subset_dense_map_evalFinset_eq dense_univ fun I _ => ?_⟩
  rw [wiener, Measure.map_map (ContinuousMap.measurable_evalFinset I) hm,
    Measure.map_map (ContinuousMap.measurable_evalFinset I) measurable_samplePath]
  simp only [Function.comp_def, ContinuousMap.evalFinset_def]
  exact (hX.hasLaw I).map_eq.trans (isPreBrownianReal_gluedWienerProcess.hasLaw I).map_eq.symm

lemma late_preserving (r : ℝ≥0) : MeasurePreserving (late r) WP wiener :=
  preserving_of_preBrownian (measurable_late r) (isPreBrownianReal_gluedWienerProcess.shift r)

private lemma scaled_cut_preserving {X : WienerSample → Trace} (hm : Measurable X)
    (hX : IsPreBrownianReal (fun t x => X x t) WP) {s : ℝ≥0} (hs : 0 < s) (d : ℝ≥0) :
    MeasurePreserving (fun x => (⟨fun t => X x (s * min d t) / √(s:ℝ), by fun_prop⟩ : Trace))
      WP (reference d) := by
  let Y : WienerSample → Trace := fun x => ⟨fun t => X x (s*t) / √(s:ℝ), by fun_prop⟩
  have hmY : Measurable Y := ContinuousMap.measurable_iff_eval.mpr fun t =>
    ((ContinuousMap.measurable_eval (s*t)).comp hm).div_const _
  have hY : IsPreBrownianReal (fun t x => Y x t) WP := by
    apply (hX.smul hs.ne').congr
    exact fun t => Eventually.of_forall fun x => by simp [Y, div_eq_mul_inv, mul_comm]
  exact (show MeasurePreserving (cut d) wiener (reference d) from ⟨measurable_cut d, rfl⟩).comp
    (preserving_of_preBrownian hmY hY)

lemma early_preserving {s : ℝ≥0} (hs : 0 < s) :
    MeasurePreserving (early s) WP (reference 1) :=
  scaled_cut_preserving measurable_samplePath isPreBrownianReal_gluedWienerProcess hs 1

/-- Split at `r` using just the coordinate measurability of each side of the cut. -/
private lemma indep_at_cut (r : ℝ≥0) {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f : WienerSample → α} {g : WienerSample → β}
    (hf : ∀ m : MeasurableSpace WienerSample,
      (∀ t, t ≤ r → Measurable[m] (W t)) → Measurable[m] f)
    (hg : ∀ m : MeasurableSpace WienerSample,
      (∀ t, Measurable[m] (fun x => W (r+t) x - W r x)) → Measurable[m] g) :
    IndepFun f g WP := by
  let past := fun x (t : Set.Iic r) => W t x
  let future := fun x t => W (r+t) x - W r x
  have hi : Indep (MeasurableSpace.pi.comap past) (MeasurableSpace.pi.comap future) WP :=
    (isPreBrownianReal_gluedWienerProcess.indepFun_shift r).symm
  refine indep_of_indep_of_le hi ?_ ?_
  · let : MeasurableSpace WienerSample := MeasurableSpace.pi.comap past
    exact measurable_iff_comap_le.mp (hf inferInstance fun t ht =>
      (comap_measurable past).eval (a := ⟨t, ht⟩))
  · let : MeasurableSpace WienerSample := MeasurableSpace.pi.comap future
    exact measurable_iff_comap_le.mp (hg inferInstance fun t =>
      (comap_measurable future).eval (a := t))

theorem triple_preserving {s : ℝ≥0} (hs : 0 < s) (d : ℝ≥0) :
    MeasurePreserving (fun x => (early s x, draw s d x, late (s+s*d) x)) WP
      ((reference 1).prod ((reference d).prod wiener)) := by
  have hd : MeasurePreserving (draw s d) WP (reference d) :=
    scaled_cut_preserving (measurable_late s) (isPreBrownianReal_gluedWienerProcess.shift s) hs d
  have he := early_preserving hs
  have hl := late_preserving (s+s*d)
  have hdl : IndepFun (draw s d) (late (s+s*d)) WP := by
    apply indep_at_cut (s+s*d)
    · intro m h
      exact ContinuousMap.measurable_iff_eval.mpr fun t =>
        ((h (s + s * min d t) (add_le_add_right (mul_le_mul_right (min_le_left d t) s) s)).sub
          (h s le_self_add)).div_const _
    · exact fun _ h => ContinuousMap.measurable_iff_eval.mpr h
  have hall : IndepFun (early s) (fun x => (draw s d x, late (s+s*d) x)) WP := by
    apply indep_at_cut s
    · intro m h
      exact ContinuousMap.measurable_iff_eval.mpr fun t =>
        (h (s * min 1 t) (by simpa using mul_le_mul_right (min_le_left 1 t) s)).div_const _
    · intro m h
      refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.mpr fun t =>
        (h (s * min d t)).div_const _) (ContinuousMap.measurable_iff_eval.mpr fun t => ?_)
      change Measurable[m] (fun x => W (s+s*d+t) x - W (s+s*d) x)
      simpa only [Pi.sub_def, add_assoc, sub_sub_sub_cancel_right] using (h (s*d+t)).sub (h (s*d))
  have hm := hd.measurable.prodMk hl.measurable
  refine ⟨he.measurable.prodMk hm, ?_⟩
  rw [hall.map_prod_eq_prod_map_map he.measurable.aemeasurable hm.aemeasurable,
    hdl.map_prod_eq_prod_map_map hd.measurable.aemeasurable hl.measurable.aemeasurable,
    he.map_eq, hd.map_eq, hl.map_eq]

end
end CriticalOverlap
