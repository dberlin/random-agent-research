module

public import PachGramVolume

@[expose] public section
noncomputable section
namespace PachSelection.FloorLayer
open MeasureTheory Real Module Metric Set
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem power (p : ℝ) (hp : 0 ≤ p) {r : ℝ} (hr : 0 ≤ r) :
    (∫⁻ t in Ioc 0 r, ENNReal.ofReal (t ^ p)) = ENNReal.ofReal (r^(p+1)/(p+1)) := by
  have c : Continuous (fun t : ℝ => t ^ p) := continuous_id.rpow_const fun _ => Or.inr hp
  have hi : IntegrableOn (fun t : ℝ => t^p) (Icc 0 r) := c.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 r)] (fun t : ℝ => t ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact rpow_nonneg ht.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioc_subset_Icc_self) hn,
    ← intervalIntegral.integral_of_le hr,integral_rpow (Or.inl (by linarith : -1 < p)),
    zero_rpow (by linarith : p+1 ≠ 0),sub_zero]

private theorem complement (p : ℝ) (hp : 0 ≤ p) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal ((1-t)^p)) = ENNReal.ofReal (1/(p+1)) := by
  have c : Continuous (fun t : ℝ => (1-t)^p) :=
    (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hp
  have hi : IntegrableOn (fun t : ℝ => (1-t)^p) (Icc 0 1) := c.integrableOn_Icc
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t : ℝ => (1-t)^p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact rpow_nonneg (sub_nonneg.mpr ht.2) _
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioc_subset_Icc_self) hn,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (f := fun t => t^p),sub_self,sub_zero,
    integral_rpow (Or.inl (by linarith : -1 < p)),zero_rpow (by linarith : p+1 ≠ 0),sub_zero,one_rpow]

variable (B : E →ₗ[ℝ] E) (hB : Function.Injective B)

def cutoff (v : E) := (1 + ‖B v‖^2)⁻¹

omit [MeasurableSpace E] [BorelSpace E] in
theorem cutoff_cont : Continuous (cutoff B) := by
  have c := B.continuous_of_finiteDimensional
  unfold cutoff
  fun_prop (disch := intro x; positivity)

include hB in
omit [MeasurableSpace E] [BorelSpace E] in
theorem det_pos : 0 < |B.det| := by
  let e := LinearEquiv.ofBijective B ⟨hB,LinearMap.injective_iff_surjective.mp hB⟩
  exact abs_pos.mpr e.isUnit_det'.ne_zero

include hB in
private theorem section_volume {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    volume {v | t ≤ cutoff B v} =
      ENNReal.ofReal (ballKappa (finrank ℝ E) * ((1-t)/t)^((finrank ℝ E:ℝ)/2) / |B.det|) := by
  let r := √((1-t)/t)
  let A := {v | t ≤ cutoff B v}
  have p := ht.1
  have q := sub_nonneg.mpr ht.2
  have h (v : E) : v ∈ A ↔ B v ∈ closedBall (0:E) r := by
    simp only [A,mem_ofPred_eq,cutoff,mem_closedBall,dist_zero_right,r]
    rw [← one_div,le_div_iff₀ (by positivity),← sq_le_sq₀ (norm_nonneg _) (sqrt_nonneg _),
      sq_sqrt (div_nonneg q p.le),le_div_iff₀ p]
    constructor <;> intro h <;> linarith
  have e : B '' A = closedBall 0 r := by
    ext x
    obtain ⟨v,rfl⟩ := LinearMap.injective_iff_surjective.mp hB x
    exact (hB.mem_set_image).trans (h v)
  have a : volume A ≠ ⊤ := by
    have fe : volume (closedBall (0:E) r) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
    rw [← e,Measure.addHaar_image_linearMap] at fe
    intro H
    exact fe (by rw [H,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (det_pos B hB)).ne'])
  have v := volume_real_closedBall_eq_kappa E (show 0 ≤ r from sqrt_nonneg _)
  rw [← e,Measure.real,Measure.addHaar_image_linearMap,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at v
  have e' : r ^ finrank ℝ E = ((1-t)/t)^((finrank ℝ E:ℝ)/2) := by
    rw [show r = _ from sqrt_eq_rpow _,← rpow_mul_natCast (div_nonneg q p.le)]
    congr 1; ring
  rw [e'] at v
  rw [← v,mul_div_cancel_left₀ _ (det_pos B hB).ne',ENNReal.ofReal_toReal a]

include hB in
theorem integrable : Integrable (fun v => (1+‖B v‖^2)^(-((finrank ℝ E:ℝ)+2)/2)) := by
  let e := (LinearEquiv.ofBijective B ⟨hB,LinearMap.injective_iff_surjective.mp hB⟩).toContinuousLinearEquiv
  let := e.isAddHaarMeasure_map (volume : Measure E)
  have i := integrable_rpow_neg_one_add_norm_sq (μ := volume.map e)
    (show (finrank ℝ E:ℝ) < (finrank ℝ E:ℝ)+2 by linarith)
  exact e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.integrable_map_iff.mp i

include hB in
/-- Layer coordinates `0 < t ≤ (1+‖Bv‖²)⁻¹` cancel `t^(k/2)` against the radius
to the power `k`, leaving the elementary integral of `(1-t)^(k/2)`. -/
theorem integral :
    (∫ v, (1 + ‖B v‖^2)^(-((finrank ℝ E:ℝ)+2)/2)) = ballKappa (finrank ℝ E) / |B.det| := by
  let k := finrank ℝ E
  let p := (k:ℝ)/2
  have hp : 0 ≤ p := by unfold p; positivity
  let f := fun t : ℝ => fun v : E => if t ≤ cutoff B v then ENNReal.ofReal (t^p) else 0
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    exact Measurable.ite (measurableSet_le measurable_fst ((cutoff_cont B).measurable.comp measurable_snd))
      (by fun_prop) measurable_const
  have hf₁ (v : E) : (∫⁻ t, f t v ∂μ) = ENNReal.ofReal ((1 + ‖B v‖^2)^(-((k:ℝ)+2)/2)/(p+1)) := by
    have hl : cutoff B v ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have h : (fun t => f t v) = (Iic (cutoff B v)).indicator (fun t : ℝ => ENNReal.ofReal (t^p)) := rfl
    unfold μ
    rw [h,setLIntegral_indicator measurableSet_Iic,Set.inter_comm,Ioc_inter_Iic,min_eq_right hl,
      power p hp (by unfold cutoff; positivity),cutoff,inv_rpow (by positivity),← rpow_neg (by positivity)]
    rw [show -(p+1) = -((k:ℝ)+2)/2 by unfold p; ring]
  have hf₂ : ∀ᵐ t ∂μ, (∫⁻ v, f t v) = ENNReal.ofReal (ballKappa k / |B.det|) *
      ENNReal.ofReal ((1-t)^p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h : f t = {v | t ≤ cutoff B v}.indicator (fun _ => ENNReal.ofReal (t^p)) := rfl
    have hpos := ht.1
    have hs := sub_nonneg.mpr ht.2
    rw [h,lintegral_indicator (measurableSet_le measurable_const (cutoff_cont B).measurable),
      setLIntegral_const,section_volume B hB ht,← ENNReal.ofReal_mul (rpow_nonneg hpos.le _),
      ← ENNReal.ofReal_mul' (rpow_nonneg hs _)]
    change ENNReal.ofReal (t^p * (ballKappa k * ((1-t)/t)^p / |B.det|)) = _
    rw [div_rpow hs hpos.le]
    have tp := rpow_pos_of_pos hpos p
    congr 1
    field_simp
  have h := lintegral_lintegral_swap (μ := μ) (ν := volume) hf.aemeasurable
  change (∫⁻ t, ∫⁻ v, f t v ∂volume ∂μ) = ∫⁻ v, ∫⁻ t, f t v ∂μ ∂volume at h
  simp_rw [hf₁] at h
  rw [lintegral_congr_ae hf₂,lintegral_const_mul _ (by fun_prop),
    show (∫⁻ t, ENNReal.ofReal ((1-t)^p) ∂μ) = _ from complement p hp] at h
  have hiB := integrable B hB
  have pos : 0 < p+1 := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (hiB.div_const (p+1))
      (ae_of_all _ fun v => div_nonneg (rpow_nonneg (by positivity) _) pos.le),integral_div,
    ← ENNReal.ofReal_mul' (by positivity)] at h
  have hn : 0 ≤ ballKappa k := measureReal_nonneg
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (div_nonneg
    (integral_nonneg (fun _ => rpow_nonneg (by positivity) _)) pos.le),mul_one_div] at he
  rw [div_eq_mul_inv,div_eq_mul_inv _ (p+1)] at he
  exact mul_right_cancel₀ (inv_ne_zero pos.ne') he.symm

#check integral
#print axioms integral

end PachSelection.FloorLayer
