module

public import VolumeMomentLimit
public import VolumeMomentRadial
public import FacetAssembly

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Pointwise

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- Cancel the common dilation and density factors before taking a derivative at zero. -/
theorem tangent_laplace_lower {u : I → E} (hu : ∀ i, ‖u i‖ = 1) (c : ℝ) (hc : 0 < c) :
    (∫ x in Icc (-1 : ℝ) 1, Real.exp (c * -(x ^ 2))) ^ d ≤
      ∫ x in {y | ∀ i, ⟪u i, y⟫ ≤ (1 : ℝ)}, Real.exp (c * -(‖x‖ ^ 2)) := by
  let s := Real.sqrt (2 * c)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 / 2 = c := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    ring
  let K := {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)}
  have hK : MeasurableSet K := measurable_facets u (fun _ => 1)
  have hsub : {x | ∀ i, ⟪u i, x⟫ ≤ s} ⊆ s • K := by
    intro x hx
    refine mem_smul_set.mpr ⟨s⁻¹ • x, ?_, smul_inv_smul₀ hs.ne' x⟩
    intro i
    rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hs, one_mul]
    exact hx i
  have hbound := (gaussian_orthoplex u hu s hs).1.trans (measureReal_mono hsub)
  rw [standard_mass_radial hs, stdGaussian_real_radial_smul hK hs, hs2, mul_pow] at hbound
  exact (mul_le_mul_iff_right₀ (pow_pos (mul_pos hs (gaussianPDFReal_pos 0 1 0 one_ne_zero)) d)).mp hbound

/-- Among tangent bodies whose volume equals the cube's, the uniform second moment
cannot exceed that of the cube. -/
theorem volume_moment_upper [NeZero d] {u : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (hc : IsCompact {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)})
    (heq : volume {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)} = ENNReal.ofReal ((2 : ℝ) ^ d)) :
    (∫ x in {y | ∀ i, ⟪u i, y⟫ ≤ (1 : ℝ)}, ‖x‖ ^ 2) ≤
      d * volume.real {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)} / 3 := by
  refine moment_upper_of_laplace hc ?_ (tangent_laplace_lower hu)
  rw [measureReal_def, heq, ENNReal.toReal_ofReal (by positivity)]

end GaussianOrthoplex
