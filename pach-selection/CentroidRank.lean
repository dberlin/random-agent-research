module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PachSelection.Centroid
open MeasureTheory Filter Set Real
open scoped ENNReal
variable {E : Type} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}

def tail (μ : Measure E) (f : E → ℝ) (t : ℝ) := μ.real {x | t ≤ f x}

def root (μ : Measure E) (f : E → ℝ) (t : ℝ) := √(√(tail μ f t))

lemma fourth (μ : Measure E) (f : E → ℝ) (t : ℝ) : root μ f t ^ 4 = tail μ f t := by
  rw [root,show 4 = 2*2 from rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (show 0 ≤ tail μ f t from measureReal_nonneg)]

lemma root_nonneg (μ : Measure E) (f : E → ℝ) (t : ℝ) : 0 ≤ root μ f t := sqrt_nonneg _

variable [IsProbabilityMeasure μ]

lemma tail_anti (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) : Antitone (tail μ f) :=
  fun _ _ h => measureReal_mono fun _ hx => h.trans hx

lemma root_anti (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) : Antitone (root μ f) :=
  fun _ _ h => sqrt_le_sqrt (sqrt_le_sqrt (tail_anti μ f h))

lemma root_le (μ : Measure E) [IsProbabilityMeasure μ] (f : E → ℝ) (t : ℝ) : root μ f t ≤ 1 := by
  have h : tail μ f t ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  simpa only [root,sqrt_one] using sqrt_le_sqrt (sqrt_le_sqrt h)

variable [TopologicalSpace E] [BorelSpace E] [Measure.InnerRegular μ]

/-- Take the lowest point of a compact subevent. This proves the
    lower-tail estimate even when the pushforward has atoms. -/
lemma rank_bound (hf : Continuous f) {u : ℝ} (hu : 0 ≤ u) :
    μ.real {x | tail μ f (f x) < u} ≤ u := by
  let S := {x | tail μ f (f x) < u}
  have meas : MeasurableSet S := measurableSet_lt ((tail_anti μ f).measurable.comp hf.measurable)
    measurable_const
  by_contra! bad
  have le : ENNReal.ofReal u < μ S := by
    rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ S),ENNReal.toReal_ofReal hu]
    exact bad
  obtain ⟨A,hA,hc,lt⟩ := meas.exists_lt_isCompact le
  have ne : A.Nonempty := nonempty_of_measure_ne_zero ((bot_le.trans_lt lt).ne')
  obtain ⟨z,hz,low⟩ := hc.exists_isMinOn ne hf.continuousOn
  have sub : A ⊆ {x | f z ≤ f x} := fun _ h => low h
  have top : tail μ f (f z) < u := hA hz
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ A),ENNReal.toReal_ofReal hu] at lt
  exact lt.not_ge ((measureReal_mono sub).trans top.le)

lemma coverage (hf : Continuous f) {s : ℝ} (hs : 0 ≤ s) :
    1-s^4 ≤ μ.real {x | s ≤ root μ f (f x)} := by
  let B := {x | tail μ f (f x) < s^4}
  have meas : MeasurableSet B := measurableSet_lt ((tail_anti μ f).measurable.comp hf.measurable)
    measurable_const
  have sub : Bᶜ ⊆ {x | s ≤ root μ f (f x)} := by
    intro x hx
    have le : s^4 ≤ tail μ f (f x) := le_of_not_gt hx
    rw [← fourth] at le
    exact le_of_not_gt fun h => le.not_gt (pow_lt_pow_left₀ h (root_nonneg ..) (by decide))
  refine le_trans ?_ (measureReal_mono sub)
  rw [probReal_compl_eq_one_sub meas]
  exact sub_le_sub_left (rank_bound hf (pow_nonneg hs 4)) _

end PachSelection.Centroid
