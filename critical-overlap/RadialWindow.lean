module
public import LogBlock
public import PaperLib.Probability.BrownianMotion.KilledBessel

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter PaperLib.ProbabilityTheory
open scoped NNReal ENNReal Topology Classical

abbrev WindowSample := ℝ × Trace × Trace

def windowBase (d : ℝ≥0) : Measure WindowSample :=
  (volume.restrict (Set.Ioi 0)).prod ((reference d).prod (reference d))

instance (d : ℝ≥0) : SigmaFinite (windowBase d) := by unfold windowBase; infer_instance

def gap (a b : ℝ) (d : ℝ≥0) (z : WindowSample) := z.1 - combine a b z.2 d

def clear (a b : ℝ) (d : ℝ≥0) : Set WindowSample :=
  {z | ceiling d (combine a b z.2) ≤ z.1}

lemma measurable_gap (a b : ℝ) (d : ℝ≥0) : Measurable (gap a b d) :=
  measurable_fst.sub ((continuous_eval_const d).measurable.comp
    ((measurable_combine _ _).comp measurable_snd))

lemma measurableSet_clear (a b : ℝ) (d : ℝ≥0) : MeasurableSet (clear a b d) :=
  measurableSet_le ((measurable_ceiling _).comp ((measurable_combine _ _).comp measurable_snd))
    measurable_fst

lemma gap_nonneg {a b : ℝ} {d : ℝ≥0} {z : WindowSample} (hz : z ∈ clear a b d) :
    0 ≤ gap a b d z := by
  apply sub_nonneg.mpr
  exact (le_processRunningMax_of_mem_Icc (X := fun t (y : Trace) => y t)
    (combine a b z.2).continuous ⟨bot_le, le_rfl⟩).trans hz

/-- The BES(3) entrance density at time one is `2*x^2*φ(x)`. On a window
of length `d` its conditional path law is the Doob transform of killed
Brownian motion by the harmonic function `x`. Cancelling one factor of the
initial height against the denominator leaves the following joint density.
The two Brownian coordinates are in the mask and input basis. -/
def radialWeight (a b : ℝ) (d : ℝ≥0) (z : WindowSample) :=
  (clear a b d).indicator (fun y => 2*y.1*heatKernel1D 1 y.1 * gap a b d y) z

lemma measurable_radialWeight (a b : ℝ) (d : ℝ≥0) : Measurable (radialWeight a b d) := by
  unfold radialWeight
  refine Measurable.indicator ?_ (measurableSet_clear _ _ _)
  simp only [heatKernel1D_of_pos (by norm_num : (0:ℝ) < 1)]
  have := measurable_gap a b d
  fun_prop

/-- The conditional density obtained by integrating out the early and the
late part of a finite Brownian survival event. The three scalar parameters
are initial barrier, inverse remaining scale and total survival probability. -/
def finiteWeight (a b : ℝ) (d : ℝ≥0) (x v p : ℝ) (z : WindowSample) :=
  (clear a b d).indicator (fun y => dirichletHalfLineKernel 1 x y.1 *
    normalBand (gap a b d y * v) / p) z

def blockMean (a b : ℝ) (d : ℝ≥0) (f : Trace × Trace → ℝ) :=
  ∫ z, radialWeight a b d z * f z.2 ∂windowBase d

end
end CriticalOverlap
