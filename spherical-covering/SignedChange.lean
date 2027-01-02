module

public import SignedCentroid
public import SignedCutoff

@[expose] public section

namespace SphericalCovering.SignedCentroid

open Module MeasureTheory Measure ProbabilityTheory AngularLoss FrameProbability
open Finset (sum_congr sum_mul mul_sum)
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] {B : Basis (Fin n) ℝ E}

private theorem cone_eq (n : ℕ) : volume.restrict (positiveCone n) = orthant (Fin n) := by
  apply Measure.restrict_congr_set
  have h := IsCompleteFan.ae_regular (fun _ : Unit => Pi.basisFun ℝ (Fin n))
    (Measure.AbsolutelyContinuous.rfl (μ := volume))
  filter_upwards [h] with x hx
  simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply] at hx
  change (∀ i, 0 < x i) ↔ ∀ i, 0 ≤ x i
  exact ⟨fun h i => (h i).le, fun h i => lt_of_le_of_ne (h i) (hx () i).symm⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem quad (B : Basis (Fin n) ℝ E) (x : Fin n → ℝ) :
    gramQuadratic (chamberDeformation B 0 0) 0 0 x = ‖B.equivFun.symm x‖^2 := by
  simp only [gramQuadratic, chamber_gram, ← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [Basis.equivFun_symm_apply B x]
  rw [sum_inner]
  simp only [real_inner_smul_left]

/-- The Gaussian normalizing constant and the basis Jacobian are independent
of the observable. They cancel against the mass of the same chamber. -/
private theorem coordinates (B : Basis (Fin n) ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
      (∫ x in basisInterior B, f (B.equivFun x) ∂stdGaussian E) =
        c * ∫ w, f w * weight (SignedSurvival.matrix B) 1 w ∂orthant (Fin n) := by
  let ν := (volume : Measure E).map B.equivFun
  let Z := (Real.pi / (1/2)) ^ ((finrank ℝ E : ℝ)/2)
  have hZ : 0 < Z := by unfold Z; positivity
  let c : ℝ := ν.addHaarScalarFactor volume
  have hc : 0 < c := NNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume)
  refine ⟨c/Z, div_pos hc hZ, fun f hf => ?_⟩
  let g := fun w => f w * weight (SignedSurvival.matrix B) 1 w
  have hm : Measurable B.equivFun := B.equivFun.continuous_of_finiteDimensional.measurable
  have hg : Measurable g := hf.mul (weight_continuous (gram_continuous _ _ _) _).measurable
  have ht := setIntegral_map (μ := (volume : Measure E)) open_positiveCone.measurableSet
    hg.aestronglyMeasurable hm.aemeasurable
  have hd : Measurable (fun x : E => Axial.axialDensity (finrank ℝ E) ‖x‖) := by
    unfold Axial.axialDensity; fun_prop
  rw [Axial.gaussian_density, setIntegral_withDensity_eq_setIntegral_toReal_smul hd
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ (open_basisInterior B).measurableSet]
  have he (x : E) : (Axial.axialDensity (finrank ℝ E) ‖x‖).toReal • f (B.equivFun x) =
      g (B.equivFun x) / Z := by
    rw [Axial.axialDensity, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    change _ = f (B.equivFun x) * Real.exp
      (-gramQuadratic (chamberDeformation B 0 0) 0 0 (B.equivFun x)/(2*1)) / Z
    rw [quad, LinearEquiv.symm_apply_apply, show -(1/2:ℝ)*‖x‖^2 = -‖x‖^2/(2*1) by ring]
    unfold Z
    ring
  simp_rw [he]
  rw [integral_div, basisInterior, ← ht]
  change (∫ w in positiveCone n, g w ∂ν)/Z = c/Z * ∫ w, g w ∂orthant (Fin n)
  rw [isAddLeftInvariant_eq_smul ν volume, Measure.restrict_smul, integral_smul_nnreal_measure,
    cone_eq]
  change c * _ / Z = _
  ring

theorem chamber_integral (hs : Signed (SignedSurvival.matrix B) 1) (hn : 0 < (n:ℝ)) :
    0 < (stdGaussian E).real (basisInterior B) ∧
    ∀ f : (Fin n → ℝ) → ℝ, Measurable f →
      (∫ x in basisInterior B, f (B.equivFun x) ∂stdGaussian E) =
        (stdGaussian E).real (basisInterior B) *
          ∫ w, f w * AngularLoss.density (SignedSurvival.matrix B) 1 w ∂orthant (Fin n) := by
  obtain ⟨c, hc, he⟩ := coordinates B
  have hp := mass_pos hs (gram_continuous _ _ _) zero_lt_one (by simpa using hn)
  have hm : (stdGaussian E).real (basisInterior B) = c * mass (SignedSurvival.matrix B) 1 := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one, one_mul, mass] using
      he (fun _ => 1) measurable_const
  refine ⟨hm.symm ▸ mul_pos hc hp, fun f hf => ?_⟩
  rw [he f hf, hm]
  simp only [AngularLoss.density, ← mul_div_assoc, integral_div]
  field_simp

section
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
private theorem angular_coord_measurable (B : Basis (Fin n) ℝ E) (i : Fin n) :
    Measurable (fun x => angularW (chamberDeformation B 0 0) 0 0 1 x i) :=
  (measurable_pi_apply i).comp
    ((measurable_const.div (gramQuadratic_continuous _ _ _).sqrt.measurable).smul measurable_id)

private theorem angular_coord_integrable (hs : Signed (SignedSurvival.matrix B) 1)
    (hn : 0 < (n:ℝ)) (i : Fin n) :
    Integrable (fun w => angularW (chamberDeformation B 0 0) 0 0 1 w i *
      AngularLoss.density (SignedSurvival.matrix B) 1 w) (orthant (Fin n)) := by
  have h := (angularW_first_moment (D := chamberDeformation B 0 0) (d := 0) (a := 0) hs hn
    zero_lt_one (H := fun x => |x i|) (continuous_apply i).abs (fun _ => abs_nonneg _)
    (by intro r hr x; rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr])).1
  apply h.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  exact congrArg (fun t => t * AngularLoss.density (SignedSurvival.matrix B) 1 w)
    (abs_of_nonneg (show 0 ≤ angularW (chamberDeformation B 0 0) 0 0 1 w i from
      mul_nonneg (by positivity) (hw i)))

private theorem angular_coord (B : Basis (Fin n) ℝ E) (i : Fin n) (x : E) :
    angularW (chamberDeformation B 0 0) 0 0 1 (B.equivFun x) i =
      Real.sqrt n / ‖x‖ * B.equivFun x i := by
  rw [angularW, quad, LinearEquiv.symm_apply_apply, Real.sqrt_sq (norm_nonneg _), mul_one]
  rfl

end

theorem row_coefficient (hs : Signed (SignedSurvival.matrix B) 1) (hn : 0 < (n:ℝ)) (i : Fin n) :
    (∫ x in basisInterior B, Real.sqrt n / ‖x‖ * B.equivFun x i ∂stdGaussian E) =
      (stdGaussian E).real (basisInterior B) * chamberL B i := by
  simpa only [angular_coord, chamberL, angularMean, SignedSurvival.matrix] using
    (chamber_integral hs hn).2 _ (angular_coord_measurable B i)

theorem row_axial (hs : Signed (SignedSurvival.matrix B) 1) (hn : 0 < (n:ℝ)) (i : Fin n) :
    (∫ x in basisInterior B, Real.sqrt n / ‖x‖ * ⟪B i, x⟫ ∂stdGaussian E) =
      (stdGaussian E).real (basisInterior B) * ⟪B i, B.equivFun.symm (chamberL B)⟫ := by
  let W := angularW (chamberDeformation B 0 0) 0 0 1
  let f := fun w => ∑ j, ⟪B i, B j⟫ * W w j
  have hf : Measurable f := Finset.measurable_fun_sum _ fun j _ =>
    measurable_const.mul (angular_coord_measurable B j)
  have e (w : Fin n → ℝ) : (∑ j, ⟪B i, B j⟫ * w j) = ⟪B i, B.equivFun.symm w⟫ := by
    rw [Basis.equivFun_symm_apply, inner_sum]
    exact sum_congr rfl fun j _ => by rw [real_inner_smul_right, mul_comm]
  have ex (x) : f (B.equivFun x) = Real.sqrt n / ‖x‖ * ⟪B i, x⟫ := by
    simp only [f, W, angular_coord, mul_left_comm (⟪B i, B _⟫) (Real.sqrt n / ‖x‖)]
    rw [← mul_sum, e, LinearEquiv.symm_apply_apply]
  simp_rw [← ex]
  rw [(chamber_integral hs hn).2 f hf, ← e]
  congr 1
  simp only [f, W, sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun j _ => (angular_coord_integrable hs hn j).const_mul ⟪B i, B j⟫)]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

end
end SphericalCovering.SignedCentroid
