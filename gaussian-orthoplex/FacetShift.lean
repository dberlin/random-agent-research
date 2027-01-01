module

public import FacetDomination

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace GaussianOrthoplex
noncomputable section

def shiftedMass (t : ℝ) (g : ℝ → ℝ) (r : ℝ) := ∫ s in Iic t, shiftIntegrand t g r s

theorem shift_density (t r s : ℝ) :
    gaussianPDFReal 0 1 0 * Real.exp (shiftExponent t r s) =
      gaussianPDFReal 0 1 ((1 + r) * s + r * t) := by
  have he : shiftExponent t r s = -((1 + r) * s + r * t) ^ 2 / 2 := by
    unfold shiftExponent
    ring
  simp [gaussianPDFReal, he]

private theorem shift_deriv (t : ℝ) (g : ℝ → ℝ) (r s : ℝ) :
    HasDerivAt (fun x => shiftIntegrand t g x s) (shiftDerivative t g r s) r := by
  have hid := hasDerivAt_id' r
  have hp : HasDerivAt (fun x => shiftExponent t x s)
      (-(s ^ 2 + t * s) - r * (s + t) ^ 2) r := by
    unfold shiftExponent
    convert ((hasDerivAt_const r (-s ^ 2 / 2)).sub (hid.mul_const (s ^ 2 + t * s))).sub
      (((hid.pow 2).mul_const ((s + t) ^ 2)).div_const 2) using 1
    norm_num
    ring
  unfold shiftIntegrand shiftDerivative
  convert ((((hid.const_add 1).mul_const (gaussianPDFReal 0 1 0)).mul hp.exp).mul_const (g s)) using 1
  ring

private theorem standard_set_integral (t : ℝ) (g : ℝ → ℝ) :
    (∫ s in Iic t, g s ∂gaussianReal 0 1) = ∫ s in Iic t, gaussianPDFReal 0 1 s * g s := by
  rw [← integral_indicator measurableSet_Iic, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Iic t <;> simp [hs]

theorem shiftedMass_zero (t : ℝ) (g : ℝ → ℝ) :
    shiftedMass t g 0 = ∫ s in Iic t, g s ∂gaussianReal 0 1 := by
  rw [shiftedMass, standard_set_integral]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [shiftIntegrand, add_zero, one_mul, shift_density, zero_mul]

theorem shiftedMass_hasDerivAt (t : ℝ) {g : ℝ → ℝ} (hm : Measurable g) (hg : ∀ s, |g s| ≤ 1) :
    HasDerivAt (shiftedMass t g)
      (shiftedMass t g 0 - ∫ s in Iic t, (s ^ 2 + t * s) * g s ∂gaussianReal 0 1) 0 := by
  have hf : Integrable (shiftIntegrand t g 0) := by
    refine (integrable_gaussianPDFReal 0 1).mono' (by unfold shiftIntegrand shiftExponent; fun_prop) ?_
    refine Eventually.of_forall fun s => ?_
    simp only [shiftIntegrand, add_zero, one_mul, shift_density, zero_mul, norm_mul,
      Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _), Real.norm_eq_abs]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) (hg s)
  have hs : Icc (-(1 / 8 : ℝ)) (1 / 8) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨hint, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := shiftIntegrand t g) (F' := shiftDerivative t g) (bound := shiftMajorant t)
    (μ := volume.restrict (Iic t)) hs
    (Eventually.of_forall fun _ => by unfold shiftIntegrand shiftExponent; fun_prop) hf.integrableOn
    (by unfold shiftDerivative shiftExponent; fun_prop)
    (Eventually.of_forall fun s r hr => shiftDerivative_bound t hg r s (abs_le.mpr hr))
    (shiftMajorant_integrable t).integrableOn (Eventually.of_forall fun s r _ => shift_deriv t g r s)
  have he : (∫ s in Iic t, (s ^ 2 + t * s) * g s ∂gaussianReal 0 1) =
      shiftedMass t g 0 - ∫ s in Iic t, shiftDerivative t g 0 s := by
    rw [standard_set_integral, shiftedMass, ← integral_sub hf.integrableOn hint]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have h0 := shift_density t 0 s
    simp only [add_zero, zero_mul, one_mul] at h0
    unfold shiftIntegrand shiftDerivative
    simp only [← h0]
    ring
  rw [he, sub_sub_cancel]
  exact hd

end
end GaussianOrthoplex
