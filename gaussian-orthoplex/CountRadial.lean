module

public import VolumeMomentRadial
public import CountDefinitions
public import PolyhedronPadding

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Pointwise

namespace GaussianOrthoplex.Count
noncomputable section

variable {d m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def laplaceBenchmark (d m : ℕ) (c : ℝ) : ℝ :=
  (∫ x in Icc (-1 : ℝ) 1, Real.exp (c * -(x ^ 2))) ^ d *
    Real.exp (-(d : ℝ) * J (z d m) (Real.sqrt (2 * c)))

theorem laplaceBenchmark_zero (d m : ℕ) : laplaceBenchmark d m 0 = volumeBenchmark d m := by
  simp only [laplaceBenchmark, volumeBenchmark, zero_mul, Real.exp_zero, setIntegral_const,
    smul_eq_mul, mul_one, mul_zero, Real.sqrt_zero,
    Real.volume_real_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  norm_num

/-- The change of scale uses `c = t²/2`, so the derivative at zero has no factor of two. -/
theorem radial_lower {u : Fin m → E}
    (h : ∀ t : ℝ, 0 < t → benchmark d m t ≤ (stdGaussian E).real {x | ∀ i, ⟪u i, x⟫ ≤ t})
    (c : ℝ) (hc : 0 < c) :
    laplaceBenchmark d m c ≤ ∫ x in {y | ∀ i, ⟪u i, y⟫ ≤ (1 : ℝ)}, Real.exp (c * -(‖x‖ ^ 2)) := by
  let s := Real.sqrt (2 * c)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 / 2 = c := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    ring
  let K := {x | ∀ i, ⟪u i, x⟫ ≤ (1 : ℝ)}
  have hK : MeasurableSet K := polyhedron_measurable u (fun _ => 1)
  have hsub : {x | ∀ i, ⟪u i, x⟫ ≤ s} ⊆ s • K := by
    intro x hx
    refine mem_smul_set.mpr ⟨s⁻¹ • x, ?_, smul_inv_smul₀ hs.ne' x⟩
    intro i
    rw [real_inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hs, one_mul]
    exact hx i
  have hbound := (h s hs).trans (measureReal_mono hsub)
  rw [benchmark, q, standard_mass_radial hs, stdGaussian_real_radial_smul hK hs, hs2,
    mul_pow, mul_assoc] at hbound
  exact (mul_le_mul_iff_right₀ (pow_pos (mul_pos hs (gaussianPDFReal_pos 0 1 0 one_ne_zero)) d)).mp hbound

end
end GaussianOrthoplex.Count
