module
public import RadialWindow
public import ProductTests

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology Classical

/-- Length of `[1,exp u]` in ordinary time. -/
def duration (u : ℝ) := (exp u - 1).toNNReal

lemma duration_eq {u : ℝ} (hu : 0 < u) : (duration u : ℝ) = exp u - 1 :=
  Real.coe_toNNReal _ (sub_nonneg.mpr (one_le_exp_iff.mpr hu.le))

lemma duration_pos {u : ℝ} (hu : 0 < u) : 0 < duration u :=
  Real.toNNReal_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr hu))

/-- Relative entropy in its variational form: take all bounded measurable
log tests whose exponential has reference expectation at most one. Simultaneous
sign reversal of the observed increments and their Wiener reference leaves
the value unchanged. In the mask basis the first coordinate is the negative
of the observed mixed Bessel increment. -/
def windowTests (a b : ℝ) (d : ℝ≥0) : Set ℝ :=
  {z | ∃ f : Trace → ℝ, testOK (reference d) f ∧ z = blockMean a b d (fun y => f y.1)}

def incrementEntropy (ρ u : ℝ) := sSup (windowTests (√ρ) (√(1-ρ)) (duration u))

/-- Survival on the full horizon, rescaled only in space. -/
def survivor (a b σ : ℝ) (n : ℕ) := pathEvent a b n (logLength n ^ 2 / σ)

def observedMean (a b σ : ℝ) (n : ℕ) (s d : ℝ≥0) (f : Trace × Trace → ℝ) :=
  (∫ z in survivor a b σ n, f (draw s d z.1, draw s d z.2) ∂WP.prod WP) /
    (WP.prod WP).real (survivor a b σ n)

/-- A fixed log-time window whose distances from both ends diverge. -/
def interior (σ : ℝ) (s : ℕ → ℝ≥0) : Prop :=
  (∀ n, 0 < s n) ∧
  Tendsto (fun n => (logLength n ^ 2 / σ) / √(s n:ℝ)) atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => (s n:ℝ) / (n:ℝ)) atTop (𝓝 0)

end
end CriticalOverlap
