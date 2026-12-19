module
public import MaskChannel
public import BrownianGrid

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped NNReal Classical

abbrev WienerSample := ℕ → C(unitInterval, ℝ)
abbrev W := gluedWienerProcess
abbrev WP := stdWienerInfinitePi

def blend (a b : ℝ) (t : ℝ≥0) (z : WienerSample × WienerSample) :=
  a * W t z.1 + b * W t z.2

lemma measurable_blend (a b : ℝ) (t : ℝ≥0) : Measurable (blend a b t) :=
  (measurable_const.mul ((measurable_gluedWienerProcess t).comp measurable_fst)).add
    (measurable_const.mul ((measurable_gluedWienerProcess t).comp measurable_snd))

lemma continuous_blend (a b : ℝ) (z : WienerSample × WienerSample) : Continuous (blend a b · z) :=
  (continuous_const.mul (continuous_gluedWienerProcess z.1)).add
    (continuous_const.mul (continuous_gluedWienerProcess z.2))

lemma blend_zero (a b : ℝ) (z : WienerSample × WienerSample) : blend a b 0 z = 0 := by
  simp [blend,W,gluedWienerProcess_zero]

def pathEvent (a b : ℝ) (t : ℝ≥0) (h : ℝ) := {z | processRunningMax (blend a b) t z ≤ h}

lemma measurableSet_pathEvent (a b : ℝ) (t : ℝ≥0) (h : ℝ) :
    MeasurableSet (pathEvent a b t h) :=
  measurableSet_le (measurable_processRunningMax (measurable_blend a b) (continuous_blend a b) t)
    measurable_const

def pathCost (a b : ℝ) (t : ℝ≥0) (h : ℝ) := channelCost WP WP (pathEvent a b t h)

def pathGrid (a b : ℝ) (n : ℕ) (h : ℝ) :=
  {z | ∀ j : Fin (n+1), blend a b j.val z ≤ h}

lemma measurableSet_pathGrid (a b : ℝ) (n : ℕ) (h : ℝ) : MeasurableSet (pathGrid a b n h) := by
  simp only [pathGrid, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => measurableSet_le (measurable_blend _ _ _) measurable_const

end
end CriticalOverlap
