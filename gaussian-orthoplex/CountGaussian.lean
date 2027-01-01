module

public import CountStationary
public import CountPressureContinuity
public import CountEnvelope
public import CountIntegrability
public import FacetAssembly

@[expose] public section
open ProbabilityTheory MeasureTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex.Count

variable {d m : ℕ} [NeZero d] [NeZero m]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin m

omit [NeZero d] [NeZero m] in
theorem J_zero (t : ℝ) : J 0 t = 0 := by
  simp [J, b]

theorem z_twice (d : ℕ) [NeZero d] : z d (2 * d) = 0 := by
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [z, Nat.cast_mul, Nat.cast_ofNat, div_self (mul_pos zero_lt_two hd).ne', sub_self]

theorem gaussian_strict (hd : 2 ≤ d) (hm : m ≠ 2 * d) {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    {t : ℝ} (ht : 0 < t) : benchmark d m t < (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} := by
  let _ := standard_euclidean_open_pos d
  have hz : -1 < z d m := z_gt_neg_one
  refine adjusted_comparison (F := polyMass) (isCompact_unit_tuples d m)
    (pressure_probability_continuousOn (stdGaussian E) (fun v hv s _ => standard_hyperplane_null v hv s))
    (fun _ hv _ hs => pressure_probability_pos (stdGaussian E) hv hs)
    (pressure_uniform_tail (stdGaussian E)) (J_tendsto hz) (fun _ hs => J_deriv hz hs)
    (fun _ hv _ hs => count_stationary hd hm hv hs) u hu t ht

theorem gaussian_count (hd : 2 ≤ d) {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) (ht : 0 < t) :
    benchmark d m t ≤ (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t} := by
  by_cases hm : m = 2 * d
  · subst m
    rw [benchmark, z_twice, J_zero, mul_zero, Real.exp_zero, mul_one]
    exact (gaussian_orthoplex u hu t ht).1
  exact (gaussian_strict hd hm hu ht).le

end GaussianOrthoplex.Count
