module

public import Mathlib

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The density in Cartesian coordinates. -/
noncomputable def cartesianDensity (x : Fin d → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

theorem cartesianDensity_nonneg (x : Fin d → ℝ) : 0 ≤ cartesianDensity x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem cartesianDensity_integrable (d : ℕ) :
    Integrable (cartesianDensity (d := d)) volume := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun _ : Fin d => gaussianPDFReal 0 1)
    (fun _ => integrable_gaussianPDFReal _ _)

theorem cartesian_gaussian_density (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin d → ℝ => ENNReal.ofReal (cartesianDensity x)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal (cartesianDensity_integrable d).restrict
      (ae_of_all _ cartesianDensity_nonneg), volume_pi, Measure.restrict_pi_pi]
  unfold cartesianDensity
  rw [integral_fintype_prod_eq_prod (fun _ : Fin d => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 one_ne_zero (s i)).symm

theorem gaussian_density_max (x : ℝ) : gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [sq_nonneg x])) (by positivity)

theorem cartesianDensity_le (x : Fin d → ℝ) : cartesianDensity x ≤ gaussianPDFReal 0 1 0 ^ d := by
  calc
    _ ≤ ∏ _i : Fin d, gaussianPDFReal 0 1 0 := Finset.prod_le_prod₀
      (fun i _ => gaussianPDFReal_nonneg 0 1 (x i)) (fun i _ => gaussian_density_max (x i))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem stdGaussian_real_le_volume {A : Set E} (hA : MeasurableSet A) (hfin : volume A ≠ ∞) :
    (stdGaussian E).real A ≤ gaussianPDFReal 0 1 0 ^ d * volume.real A := by
  let B := (toLp 2 : (Fin d → ℝ) → E) ⁻¹' A
  have hm := PiLp.volume_preserving_toLp (Fin d)
  have hB : MeasurableSet B := hA.preimage hm.measurable
  have he : volume B = volume A := hm.measure_preimage hA.nullMeasurableSet
  have hμ : stdGaussian E A = ENNReal.ofReal (∫ x in B, cartesianDensity x) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply hm.measurable hA, cartesian_gaussian_density,
      withDensity_apply _ hB]
    exact (ofReal_integral_eq_lintegral_ofReal (cartesianDensity_integrable d).restrict
      (ae_of_all _ cartesianDensity_nonneg)).symm
  rw [measureReal_def, hμ, ENNReal.toReal_ofReal (integral_nonneg cartesianDensity_nonneg)]
  have hbf : volume B ≠ ∞ := by rwa [he]
  calc
    _ ≤ ∫ _ in B, gaussianPDFReal 0 1 0 ^ d :=
      integral_mono (cartesianDensity_integrable d).restrict
        (integrableOn_const hbf) cartesianDensity_le
    _ = _ := by
      simp only [setIntegral_const, smul_eq_mul, measureReal_def, he]
      exact mul_comm _ _

end GaussianOrthoplex
