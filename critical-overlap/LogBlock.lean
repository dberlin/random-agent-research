module
public import WienerChannel
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped NNReal Topology Classical

abbrev Trace := C(ℝ≥0, ℝ)

def samplePath (x : WienerSample) : Trace := ⟨fun t => W t x, continuous_gluedWienerProcess x⟩

lemma measurable_samplePath : Measurable samplePath :=
  ContinuousMap.measurable_iff_eval.mpr fun t => measurable_gluedWienerProcess t

/-- Unit-speed canonical Wiener law on continuous paths. -/
def wiener : Measure Trace := WP.map samplePath

instance : IsProbabilityMeasure wiener :=
  ⟨by rw [wiener, Measure.map_apply measurable_samplePath MeasurableSet.univ]; simp⟩

lemma path_preserving : MeasurePreserving samplePath WP wiener := ⟨measurable_samplePath,rfl⟩

/-- Brownian increments starting at `s`, in units of `s`, stopped after `d`
rescaled units. Thus the right endpoint in original time is `s*(1+d)`. -/
def block (s d : ℝ≥0) (x : Trace) : Trace :=
  ⟨fun t => (x (s + s * min d t) - x s) / √(s:ℝ), by fun_prop⟩

def cut (d : ℝ≥0) (x : Trace) : Trace := ⟨fun t => x (min d t), by fun_prop⟩

lemma measurable_block (s d : ℝ≥0) : Measurable (block s d) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ =>
    ((continuous_eval_const _).measurable.sub (continuous_eval_const _).measurable).div_const _

lemma measurable_cut (d : ℝ≥0) : Measurable (cut d) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => (continuous_eval_const _).measurable

def draw (s d : ℝ≥0) := block s d ∘ samplePath

lemma measurable_draw (s d : ℝ≥0) : Measurable (draw s d) :=
  (measurable_block _ _).comp measurable_samplePath

def reference (d : ℝ≥0) := wiener.map (cut d)

instance (d : ℝ≥0) : IsProbabilityMeasure (reference d) :=
  ⟨by rw [reference, Measure.map_apply (measurable_cut d) MeasurableSet.univ]; simp⟩

def combine (a b : ℝ) (z : Trace × Trace) : Trace :=
  ⟨fun t => a*z.1 t + b*z.2 t, by fun_prop⟩

def ceiling (d : ℝ≥0) (x : Trace) := processRunningMax (fun t y => y t : ℝ≥0 → Trace → ℝ) d x

lemma measurable_ceiling (d : ℝ≥0) : Measurable (ceiling d) :=
  measurable_processRunningMax (fun _ => (continuous_eval_const _).measurable) (fun y => y.continuous) d

lemma measurable_combine (a b : ℝ) : Measurable (combine a b) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t => ?_
  exact (measurable_const.mul ((continuous_eval_const t).measurable.comp measurable_fst)).add
    (measurable_const.mul ((continuous_eval_const t).measurable.comp measurable_snd))

end
end CriticalOverlap
