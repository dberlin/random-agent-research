module

public import Mathlib

@[expose] public section
open MeasureTheory ProbabilityTheory WithLp
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem standard_real_open_pos : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

theorem standard_euclidean_open_pos (d : ℕ) :
    Measure.IsOpenPosMeasure (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let : Measure.IsOpenPosMeasure (gaussianReal 0 1) := standard_real_open_pos
  rw [← map_pi_eq_stdGaussian]
  have hc : Continuous (toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  exact hc.isOpenPosMeasure_map (fun x => ⟨x.ofLp, rfl⟩)

theorem standard_unit_projection (v : E) (hv : ‖v‖ = 1) :
    (stdGaussian E).map (innerSL ℝ v) = gaussianReal 0 1 := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, hv]
  simp

theorem standard_hyperplane_null (v : E) (hv : ‖v‖ = 1) (t : ℝ) :
    stdGaussian E {x | ⟪v, x⟫ = t} = 0 := by
  have h : gaussianReal 0 1 {t} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton t)
  rw [← standard_unit_projection v hv, Measure.map_apply (innerSL ℝ v).continuous.measurable
    (measurableSet_singleton t)] at h
  exact h

end GaussianOrthoplex
