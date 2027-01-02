module

public import OrthantPrice
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace SphericalCovering

open MeasureTheory Measure Module
open scoped ENNReal NNReal

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def basisForm (b : Basis (Fin n) ℝ E) (x : Fin n → ℝ) := ‖b.equivFun.symm x‖ ^ 2

def radialDensity (x : E) := Real.exp (-‖x‖ ^ 2 / 2)

theorem basis_integrable (b : Basis (Fin n) ℝ E) : Integrable (density (basisForm b)) := by
  let L := b.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hcont : Continuous (basisForm b) :=
    b.equivFun.symm.continuous_of_finiteDimensional.norm.pow 2
  have hc : 0 < ((n : ℝ) + 1) * (‖L‖ + 1)^2 := by positivity
  apply density_integrable hcont (inv_pos.mpr hc)
  intro x
  rw [inv_mul_le_iff₀ hc, mul_assoc, basisForm]
  have hL : ‖x‖ ≤ (‖L‖ + 1) * ‖b.equivFun.symm x‖ := by
    have h := L.le_opNorm (b.equivFun.symm x)
    have he : L (b.equivFun.symm x) = x := b.equivFun.apply_symm_apply _
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hx (i : Fin n) : x i ^ 2 ≤ (‖L‖+1)^2 * ‖b.equivFun.symm x‖^2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hL) 2
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable [MeasurableSpace E] [BorelSpace E]

private theorem radial_change (b : Basis (Fin n) ℝ E) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      (∫ x in b.equivFun ⁻¹' s, radialDensity x) = c * ∫ y in s, density (basisForm b) y := by
  let ν := (volume : Measure E).map b.equivFun
  refine ⟨(ν.addHaarScalarFactor volume : ℝ),
    NNReal.coe_pos.mpr (addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume), ?_⟩
  intro s hs
  have hm : Measurable b.equivFun := b.equivFun.continuous_of_finiteDimensional.measurable
  have hd : Continuous (density (basisForm b)) := by
    have hc : Continuous (basisForm b) := b.equivFun.symm.continuous_of_finiteDimensional.norm.pow 2
    unfold density
    fun_prop
  have ht := setIntegral_map (μ := (volume : Measure E)) hs hd.aestronglyMeasurable hm.aemeasurable
  have he : (fun x => density (basisForm b) (b.equivFun x)) = radialDensity := by
    funext x
    simp [density, basisForm, radialDensity]
  rw [he] at ht
  rw [← ht]
  change (∫ y in s, density (basisForm b) y ∂ν) = _
  conv_lhs => rw [isAddLeftInvariant_eq_smul ν volume, Measure.restrict_smul,
    integral_smul_nnreal_measure]
  rfl

/-- A single absolutely continuous probability measure works for every basis.
No determinant is needed: the Haar factor cancels in the link-to-volume ratio. -/
theorem gaussian_cone_measure (b₀ : Basis (Fin n) ℝ E) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ μ ≪ volume ∧
      ∀ b : Basis (Fin n) ℝ E, 0 < μ.real (b.equivFun ⁻¹' positiveCone n) ∧
        (∑ i, μ.real (b.equivFun ⁻¹' freedCone i)) / μ.real (b.equivFun ⁻¹' positiveCone n) =
          price (basisForm b) := by
  let Z := ∫ x : E, radialDensity x
  have hz : 0 < Z := by
    obtain ⟨c, hc, he⟩ := radial_change b₀
    have hu := he Set.univ MeasurableSet.univ
    rw [Set.preimage_univ, setIntegral_univ, setIntegral_univ] at hu
    have hp : 0 < ∫ x, density (basisForm b₀) x := by
      rw [integral_pos_iff_support_of_nonneg (f := density (basisForm b₀))
        (fun x => (Real.exp_pos _).le) (basis_integrable b₀)]
      have hs : Function.support (density (basisForm b₀)) = Set.univ :=
        Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
      rw [hs]
      exact isOpen_univ.measure_pos volume Set.univ_nonempty
    unfold Z
    rw [hu]
    exact mul_pos hc hp
  have hInt : Integrable (radialDensity : E → ℝ) := by
    by_contra h
    exact hz.ne' (integral_undef h)
  let μ := (volume : Measure E).withDensity (fun x => ENNReal.ofReal (radialDensity x / Z))
  have hμ (s : Set E) (hs : MeasurableSet s) :
      μ s = ENNReal.ofReal ((∫ x in s, radialDensity x) / Z) := by
    rw [show μ = _ from rfl, withDensity_apply _ hs, ← integral_div,
      ofReal_integral_eq_lintegral_ofReal ((hInt.div_const Z).integrableOn)
        (Filter.Eventually.of_forall (fun _ => div_nonneg (Real.exp_pos _).le hz.le))]
  refine ⟨μ, ⟨?_⟩, withDensity_absolutelyContinuous _ _, fun b => ?_⟩
  · rw [hμ Set.univ MeasurableSet.univ, setIntegral_univ, div_self hz.ne', ENNReal.ofReal_one]
  obtain ⟨c, hc, hchange⟩ := radial_change b
  have he (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
      μ.real (b.equivFun ⁻¹' s) = c / Z * ∫ x in s, density (basisForm b) x := by
    have hm : Measurable b.equivFun := b.equivFun.continuous_of_finiteDimensional.measurable
    rw [measureReal_def, hμ _ (hm hs),
      hchange _ hs, ENNReal.toReal_ofReal]
    · ring
    · exact div_nonneg (mul_nonneg hc.le (integral_nonneg (fun _ => (Real.exp_pos _).le))) hz.le
  rw [he _ open_positiveCone.measurableSet]
  have hp := div_pos hc hz
  refine ⟨mul_pos hp (density_mass_pos (basis_integrable b)), ?_⟩
  simp_rw [fun i => he _ (open_freedCone i).measurableSet]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hp.ne']
  exact freed_price (basis_integrable b)

end
end SphericalCovering
