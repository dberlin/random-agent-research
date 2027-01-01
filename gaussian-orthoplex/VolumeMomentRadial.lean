module

public import VolumeDensity
public import PressureBenchmark

@[expose] public section
open MeasureTheory ProbabilityTheory Set WithLp
open scoped Pointwise

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem cartesian_radial (x : Fin d → ℝ) :
    cartesianDensity x = gaussianPDFReal 0 1 0 ^ d * Real.exp (-(‖toLp 2 x‖ ^ 2) / 2) := by
  have hprod (i : Fin d) : gaussianPDFReal 0 1 (x i) =
      gaussianPDFReal 0 1 0 * Real.exp (-((x i) ^ 2) / 2) := by
    rw [standard_pdf_exp (x i), zero_mul, zero_sub, neg_div]
  simp only [cartesianDensity, hprod, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    EuclideanSpace.real_norm_sq_eq]

/-- Radial integral formula in the same Euclidean coordinates as the tangency constraints. -/
theorem stdGaussian_real_radial {K : Set E} (hK : MeasurableSet K) :
    (stdGaussian E).real K = gaussianPDFReal 0 1 0 ^ d * ∫ x in K, Real.exp (-(‖x‖ ^ 2) / 2) := by
  let B := (toLp 2 : (Fin d → ℝ) → E) ⁻¹' K
  have hm := PiLp.volume_preserving_toLp (Fin d)
  have hB : MeasurableSet B := hK.preimage hm.measurable
  have hμ : stdGaussian E K = ENNReal.ofReal (∫ x in B, cartesianDensity x) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply hm.measurable hK, cartesian_gaussian_density,
      withDensity_apply _ hB]
    exact (ofReal_integral_eq_lintegral_ofReal (cartesianDensity_integrable d).restrict
      (ae_of_all _ cartesianDensity_nonneg)).symm
  rw [measureReal_def, hμ, ENNReal.toReal_ofReal (integral_nonneg cartesianDensity_nonneg),
    ← hm.setIntegral_preimage_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ cartesian_radial)

theorem stdGaussian_real_radial_smul {K : Set E} (hK : MeasurableSet K) {s : ℝ} (hs : 0 < s) :
    (stdGaussian E).real (s • K) = (s * gaussianPDFReal 0 1 0) ^ d *
      ∫ x in K, Real.exp (s ^ 2 / 2 * -(‖x‖ ^ 2)) := by
  have hscale := Measure.setIntegral_comp_smul_of_pos volume
    (fun x : E => Real.exp (-(‖x‖ ^ 2) / 2)) K hs
  have hex (x : E) : Real.exp (-(‖s • x‖ ^ 2) / 2) = Real.exp (s ^ 2 / 2 * -(‖x‖ ^ 2)) := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    congr 1
    ring
  simp only [hex, finrank_euclideanSpace_fin, smul_eq_mul] at hscale
  rw [stdGaussian_real_radial (hK.const_smul_of_ne_zero hs.ne'), mul_pow, hscale,
    mul_comm (s ^ d), mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero d hs.ne')]

theorem standard_mass_radial {s : ℝ} (hs : 0 < s) :
    (gaussianReal 0 1).real (Icc (-s) s) = s * gaussianPDFReal 0 1 0 *
      ∫ x in Icc (-1 : ℝ) 1, Real.exp (s ^ 2 / 2 * -(x ^ 2)) := by
  have hscale := intervalIntegral.mul_integral_comp_mul_left (f := gaussianPDFReal 0 1)
    (a := -1) (b := 1) s
  rw [mul_neg_one, mul_one] at hscale
  rw [standard_mass_integral hs, ← hscale, mul_assoc, ← integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [standard_pdf_exp (s * x)]
  congr 2
  ring

end GaussianOrthoplex
