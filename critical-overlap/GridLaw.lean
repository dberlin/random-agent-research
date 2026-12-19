module
public import Walk
public import PaperLib.Probability.Concentration.KmtBoundedMax

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset

/-- Upper barrier tested at every time, including both endpoints. -/
def grid (n : ℕ) (h : ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ j : Fin (n+1), prefixSum n j.val x ≤ h}

lemma measurableSet_grid (n : ℕ) (h : ℝ) : MeasurableSet (grid n h) := by
  simp only [grid, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_prefixSum n j.val) measurable_const

/-- Exit-free probability in a scalar i.i.d. product law. -/
def gridLaw (ν : Measure ℝ) (n : ℕ) (h : ℝ) :=
  (Measure.pi fun _ : Fin n => ν).real (grid n h)

def normalBand (x : ℝ) := (gaussianReal 0 1).real {z : ℝ | |z| ≤ x}

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

def sigma := √(∑ x, p.w x * p.z x ^ 2)

lemma sigma_pos : 0 < p.sigma := sqrt_pos.mpr p.spread

/-- Score increments have the sign opposite to the headroom walk. -/
def scoreLaw : Measure ℝ :=
  ∑ a, ENNReal.ofReal (p.w a) • Measure.dirac (-p.z a / p.sigma)

end Walk
end
end CriticalOverlap
