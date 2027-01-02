module

public import SignedCutoff
public import SignedCentroid
public import FrameAxial

@[expose] public section

/-! # Conditional first moments on a chamber

On the cone with one coordinate freed, the transverse slope and the
normalized axial coordinate have a product law. The chamber itself cuts
out the strict epigraph of the physical cutoff. Integrating there recovers
the two moments, with the square-root tilt in the coefficient row. -/

noncomputable section
namespace SphericalCovering.SignedRow
open Module Set MeasureTheory ProbabilityTheory Real FrameProbability FrameProbability.Axial
open SignedTangent SignedCutoff
open scoped ENNReal RealInnerProductSpace

private def mass (N : ℝ) := q N (N-1) (-√N)

private def sphereLaw (N : ℝ) :=
  (volume.restrict (Icc (-√N) (√N))).withDensity
    (fun z => ENNReal.ofReal (f N (N-1) z / mass N))

variable {N x : ℝ}

private lemma law_finite (hn : 3 < N) : IsFiniteMeasure (sphereLaw N) := by
  have h := (f_cont N (show 2 < N-1 by linarith)).div_const (mass N)
  exact isFiniteMeasure_withDensity_ofReal
    (h.continuousOn.integrableOn_compact isCompact_Icc).hasFiniteIntegral

private lemma law_integral (hn : 3 < N) (hx : -√N ≤ x) (hx' : x ≤ √N)
    (g : ℝ → ℝ) : (∫ z in Ioi x, g z ∂sphereLaw N) =
      (∫ z in x..√N, g z * f N (N-1) z) / mass N := by
  have hm : 0 < mass N := normalizer_pos hn
  have hc := (f_cont N (show 2 < N-1 by linarith)).div_const (mass N)
  have he : Ioi x ∩ Icc (-√N) (√N) = Ioc x (√N) := by
    ext z
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hx.trans h.1.le,h.2⟩⟩
  rw [sphereLaw,restrict_withDensity measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    he,integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hx',← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z hz
  have hp : 0 ≤ rad N z := by
    unfold rad
    nlinarith [sq_sqrt (show 0 ≤ N by linarith),mul_nonneg (sub_nonneg.mpr hz.2)
      (sub_nonneg.mpr (hx.trans hz.1.le))]
  have hf : 0 ≤ f N (N-1) z := rpow_nonneg hp _
  rw [ENNReal.toReal_ofReal (div_nonneg hf hm.le),smul_eq_mul]
  ring

private lemma law_Ioi (hn : 3 < N) (hx : -√N ≤ x) (hx' : x ≤ √N) :
    (sphereLaw N).real (Ioi x) = sphericalTail N x := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul,q,mass,sphericalTail] using
    law_integral hn hx hx' (fun _ => 1)

private lemma law_Ici (N x : ℝ) :
    (sphereLaw N).real (Ici x) = (sphereLaw N).real (Ioi x) := by
  have h : sphereLaw N ≪ (volume : Measure ℝ) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  exact measureReal_congr (h.ae_le Ioi_ae_eq_Ici.symm)

private lemma law_all (hn : 3 < N) (hx : x ≤ -√N) : (sphereLaw N).real (Ici x) = 1 := by
  have he : ∀ᵐ z ∂sphereLaw N, z ∈ Icc (-√N) (√N) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
  have hs : Ici x =ᵐ[sphereLaw N] Ici (-√N) := by
    filter_upwards [he] with z hz
    exact ⟨fun _ => hz.1,fun _ => hx.trans hz.1⟩
  rw [measureReal_congr hs,law_Ici N,law_Ioi hn le_rfl (neg_le_self (sqrt_nonneg N)),
    sphericalTail,div_self (normalizer_pos hn).ne']

private lemma law_none (hx : √N ≤ x) : (sphereLaw N).real (Ici x) = 0 := by
  rw [law_Ici N,Measure.real_def,sphereLaw,withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,show Ioi x ∩ Icc (-√N) (√N) = ∅ from
      eq_empty_of_forall_notMem (fun _ h => (not_lt.mpr (h.2.2.trans hx)) h.1)]
  simp

private def coeff (N T z : ℝ) := z - T*√(rad N z)

private lemma H_slice (hn : 3 < N) (T : ℝ) :
    (∫ z in Ioi (cut N T), z ∂sphereLaw N) =
      (sphereLaw N).real (Ioi (cut N T)) * H N (cut N T) := by
  have hp : 0 < N := by linarith
  have hm : 2 < N-1 := by linarith
  have hx := cut_mem hp T
  rw [law_integral hn hx.1.le hx.2.le,law_Ioi hn hx.1.le hx.2.le,J_integral hp hm hx,
    H,sphericalTail,mass]
  have := q_pos hp hm hx
  field_simp

private lemma L_slice (hn : 3 < N) (T : ℝ) :
    (∫ z in Ioi (cut N T), coeff N T z ∂sphereLaw N) =
      (sphereLaw N).real (Ioi (cut N T)) * L N (cut N T) := by
  have hp : 0 < N := by linarith
  have hm : 2 < N-1 := by linarith
  have hx := cut_mem hp T
  have hi : (∫ z in cut N T..√N, coeff N T z*f N (N-1) z) = I N (cut N T) := by
    rw [← I_integral hn hx]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2.le]
    intro z hz
    have hr : 0 ≤ N-z^2 := by
      nlinarith [sq_sqrt hp.le,mul_nonneg (sub_nonneg.mpr hz.2)
        (sub_nonneg.mpr (hx.1.le.trans hz.1))]
    dsimp only [coeff,rad]
    rw [sqrt_div hr,← mul_div_assoc,mul_div_right_comm,← rad,← rad,cut_slope hp T]
  rw [law_integral hn hx.1.le hx.2.le,law_Ioi hn hx.1.le hx.2.le,hi,L,sphericalTail,mass]
  have := q_pos hp hm hx
  field_simp

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : Basis (Fin n) ℝ E) (i : Fin n)

private def axial (w : E) := (√(n:ℝ)/‖w‖)*⟪b i,w⟫

private def pair (w : E) := (slopeAt b i w,axial b i w)

private lemma slope_translate (hi : ‖b i‖ = 1) (w : E) (a : ℝ) :
    slopeAt b i (w+a • b i) = slopeAt b i w := by
  simp only [slopeAt,direction,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hi,one_pow,mul_one,add_smul,add_sub_add_right_eq_sub]

private lemma slope_scale (w : E) (a : ℝ) (ha : 0 < a) : slopeAt b i (a • w) = slopeAt b i w := by
  simp only [slopeAt,direction,real_inner_smul_right,mul_smul,← smul_sub,
    NormedSpace.normalize_smul_of_pos ha]

private lemma freed_geometry (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1) {w : E}
    (hw : w ∈ basisFreed b i) :
    0 < ‖w‖ ∧ axial b i w ∈ band n ∧
    (w ∈ basisInterior b ↔ cutoff b i w < axial b i w) ∧
    coeff n (slopeAt b i w) (axial b i w) = (√(n:ℝ)/‖w‖)*b.equivFun w i := by
  have hp : 0 < (n:ℝ) := by linarith
  let z := w - ⟪b i,w⟫ • b i
  let a := ⟪b i,w⟫
  have hz : 0 < ‖z‖ := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by
      have : 3 < n := by exact_mod_cast hn
      omega)
    obtain ⟨j,hj⟩ := exists_ne i
    apply norm_pos_iff.mpr
    intro he
    have h := congrArg (fun v => b.equivFun v j) he
    simp only [z,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Basis.equivFun_self,
      ite_eq_right (Ne.symm hj),mul_zero,sub_zero,map_zero,Pi.zero_apply] at h
    exact (hw j hj).ne' h
  have hnorm : ‖z‖^2+a^2 = ‖w‖^2 := by
    unfold z a
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,hi,mul_one,sq_abs,
      real_inner_smul_right,real_inner_comm]
    ring
  have hw' : 0 < ‖w‖ := by nlinarith [norm_nonneg w,sq_pos_of_pos hz,sq_nonneg a]
  have hs : slopeAt b i w = (a-b.equivFun w i)/‖z‖ := by
    change -b.equivFun (‖z‖⁻¹ • z) i = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,show b.equivFun z i = b.equivFun w i-a by
      simp [z,a]]
    ring
  have he : 1+(a/‖z‖)^2 = ‖w‖^2/‖z‖^2 := by rw [← hnorm]; field_simp
  have hc : axial b i w = cut n (a/‖z‖) := by
    rw [cut,he,sqrt_div (sq_nonneg _),sqrt_sq hw'.le,sqrt_sq hz.le,axial]
    unfold a
    field_simp
  refine ⟨hw',hc.symm ▸ cut_mem hp _,?_,?_⟩
  · rw [cutoff,hc,(cut_strict hp).lt_iff_lt,hs,div_lt_div_iff_of_pos_right hz,sub_lt_self_iff]
    exact ⟨fun h => h i,fun h j => if hj : j = i then hj.symm ▸ h else hw j hj⟩
  rw [coeff,hc,cut_rad hp,he,sqrt_div hp.le,sqrt_div (sq_nonneg _),sqrt_sq hw'.le,
    sqrt_sq hz.le,← hc,hs,axial]
  unfold a
  field_simp
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma slope_meas : Measurable (slopeAt b i) := by
  have hc : Continuous (fun w => b.equivFun w i) :=
    (continuous_apply i).comp b.equivFunL.continuous
  exact (hc.measurable.comp (show Measurable (direction (b i)) by
    unfold direction NormedSpace.normalize; fun_prop)).neg

omit [FiniteDimensional ℝ E] in
private lemma axial_meas : Measurable (axial b i) := by unfold axial; fun_prop

private def freed := (stdGaussian E).restrict (basisFreed b i)

private instance freed_finite : IsFiniteMeasure (freed b i) := by unfold freed; infer_instance

private lemma axial_slice (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1) {s : Set ℝ} (hs : MeasurableSet s) :
    ((freed b i).restrict (slopeAt b i ⁻¹' s)).map (axial b i) =
      (freed b i) (slopeAt b i ⁻¹' s) • sphereLaw n := by
  let A := slopeAt b i ⁻¹' s
  let ν := freed b i
  have ha := (slope_meas b i) hs
  have hf := (open_basisFreed b i).measurableSet
  have hf' : ∀ᵐ w ∂ν, w ∈ basisFreed b i := ae_restrict_mem hf
  have : IsFiniteMeasure (sphereLaw n) := law_finite hn
  apply Measure.ext_of_Ici
  intro x
  rw [Measure.map_apply (axial_meas b i) measurableSet_Ici,
    Measure.restrict_apply ((axial_meas b i) measurableSet_Ici),smul_apply,smul_eq_mul,
    ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.mul_ne_top
      (measure_ne_top _ _) (measure_ne_top _ _)),ENNReal.toReal_mul]
  change ν.real (axial b i ⁻¹' Ici x ∩ A) = ν.real A * (sphereLaw n).real (Ici x)
  by_cases hl : x ≤ -√(n:ℝ)
  · rw [law_all hn hl,mul_one]
    apply measureReal_congr
    filter_upwards [hf'] with w hw
    have h := (freed_geometry b i hn hi hw).2.1
    exact and_iff_right (hl.trans h.1.le)
  by_cases hu : √(n:ℝ) ≤ x
  · rw [law_none hu,mul_zero,← measureReal_empty (μ := ν)]
    apply measureReal_congr
    filter_upwards [hf'] with w hw
    exact iff_of_false (fun h => (freed_geometry b i hn hi hw).2.1.2.not_ge
      (hu.trans h.1)) id
  have hx : x ∈ band n := ⟨lt_of_not_ge hl,lt_of_not_ge hu⟩
  have hp : 0 < (n:ℝ) := by linarith
  have hd : finrank ℝ E = n := by rw [finrank_eq_card_basis b,Fintype.card_fin]
  have hn' : 1 < n := by exact_mod_cast (show 1 < (n:ℝ) by linarith)
  have law := gaussian_axialLaw b i hn' hi hi (x/√(n:ℝ))
  have htr : transverse (b i) A := by
    intro w a
    simp only [A,mem_preimage,slope_translate b i hi]
  have hrad (w : E) (a : ℝ) (ha : 0 < a) : a • w ∈ A ↔ w ∈ A := by
    simp only [A,mem_preimage,slope_scale b i w a ha]
  have ht := law.test A ha htr hrad
  rw [gaussian_hit hn hd hi hx] at ht
  rw [law_Ici,law_Ioi hn hx.1.le hx.2.le,mul_comm]
  have he : ν.real A = (stdGaussian E).real (basisFreed b i ∩ A) := by
    unfold ν freed
    rw [Measure.real_def,Measure.real_def,Measure.restrict_apply ha,inter_comm]
  rw [he,← ht]
  unfold ν freed
  rw [Measure.real_def,Measure.restrict_apply' hf,Measure.real_def]
  congr 2
  ext w
  change (x ≤ axial b i w ∧ w ∈ A) ∧ w ∈ basisFreed b i ↔
    (w ∈ basisFreed b i ∧ x/√(n:ℝ)*‖w‖ ≤ ⟪b i,w⟫) ∧ w ∈ A
  by_cases hw : w ∈ basisFreed b i
  · have hw' := (freed_geometry b i hn hi hw).1
    have he' : x ≤ axial b i w ↔ x/√(n:ℝ)*‖w‖ ≤ ⟪b i,w⟫ := by
      rw [axial,div_mul_eq_mul_div,le_div_iff₀ hw',div_mul_eq_mul_div,
        div_le_iff₀ (sqrt_pos_of_pos hp),mul_comm (√(n:ℝ))]
    simp [hw,he']
  simp [hw]

private lemma product_law (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1) :
    (freed b i).map (pair b i) = ((freed b i).map (slopeAt b i)).prod (sphereLaw n) := by
  have : IsFiniteMeasure (sphereLaw n) := law_finite hn
  apply Measure.ext_prod
  intro s t hs ht
  have hm : Measurable (pair b i) := (slope_meas b i).prodMk (axial_meas b i)
  have he := congrArg (fun μ : Measure ℝ => μ t) (axial_slice b i hn hi hs)
  rw [Measure.map_apply (axial_meas b i) ht,Measure.restrict_apply ((axial_meas b i) ht),
    smul_apply,smul_eq_mul,inter_comm] at he
  rw [Measure.map_apply hm (hs.prod ht),Measure.prod_prod,Measure.map_apply (slope_meas b i) hs]
  exact he

private lemma cut_cont (N : ℝ) : Continuous (cut N) :=
  continuous_iff_continuousAt.mpr fun T => (cut_deriv N T).continuousAt

private lemma pair_integrable (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1) (g : ℝ × ℝ → ℝ)
    (hg : Continuous g) : Integrable (g ∘ pair b i) (freed b i) := by
  have hc : Continuous (fun w => b.equivFun w i) :=
    (continuous_apply i).comp b.equivFunL.continuous
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-C) C ×ˢ Icc (-√(n:ℝ)) (√(n:ℝ)))).exists_bound_of_continuousOn hg.continuousOn
  have hm : Measurable (pair b i) := (slope_meas b i).prodMk (axial_meas b i)
  apply (integrable_const M).mono' (hg.measurable.comp hm).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := stdGaussian E) (open_basisFreed b i).measurableSet]
    with w hw
  have hd : direction (b i) w ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,direction]
    by_cases h : w - ⟪b i,w⟫ • b i = 0
    · simp [h]
    rw [NormedSpace.norm_normalize h]
  have ht : |slopeAt b i w| ≤ C := by
    rw [slopeAt,abs_neg,← Real.norm_eq_abs]
    exact hC _ hd
  exact hM _ ⟨abs_le.mp ht,Ioo_subset_Icc_self (freed_geometry b i hn hi hw).2.1⟩

/-- A continuous test of the transverse slope and the axial coordinate can
be integrated by cutting each independent axial slice at `cut n T`. -/
private lemma row_integral (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1) (g : ℝ × ℝ → ℝ)
    (hg : Continuous g) :
    IntegrableOn (g ∘ pair b i) (basisInterior b) (stdGaussian E) ∧
    (∫ w in basisInterior b, g (pair b i w) ∂stdGaussian E) =
      ∫ T, ∫ z in Ioi (cut n T), g (T,z) ∂sphereLaw n ∂(freed b i).map (slopeAt b i) := by
  have : IsFiniteMeasure (sphereLaw n) := law_finite hn
  have hi' := pair_integrable b i hn hi g hg
  have hsub : basisInterior b ⊆ basisFreed b i := fun _ h j _ => h j
  refine ⟨IntegrableOn.mono_set hi' hsub,?_⟩
  let U := {p : ℝ × ℝ | cut n p.1 < p.2}
  have hu : MeasurableSet U :=
    (isOpen_lt ((cut_cont n).comp continuous_fst) continuous_snd).measurableSet
  have hm : Measurable (pair b i) := (slope_meas b i).prodMk (axial_meas b i)
  have hu' : pair b i ⁻¹' U ∩ basisFreed b i = basisInterior b := by
    ext w
    by_cases hw : w ∈ basisFreed b i
    · exact (and_iff_left hw).trans (freed_geometry b i hn hi hw).2.2.1.symm
    exact iff_of_false (fun h => hw h.2) (fun h => hw (hsub h))
  have hint : Integrable (U.indicator g) (((freed b i).map (slopeAt b i)).prod (sphereLaw n)) := by
    rw [← product_law b i hn hi]
    exact ((integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mpr hi').indicator hu
  calc
    _ = ∫ p in U, g p ∂(freed b i).map (pair b i) := by
      rw [setIntegral_map hu hg.aestronglyMeasurable hm.aemeasurable,freed,
        Measure.restrict_restrict (hm hu),hu']
    _ = _ := by
      rw [product_law b i hn hi,← integral_indicator hu,integral_prod _ hint]
      apply integral_congr_ae
      filter_upwards with T
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with z
      exact (indicator_comp_right (Prod.mk T) (s := U) (g := g) (x := z)).symm

/-- Axial conditional mean on the chamber, with no overall mass division. -/
theorem H_row (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1) :
    IntegrableOn (fun w => H n (cutoff b i w)) (basisInterior b) (stdGaussian E) ∧
    (∫ w in basisInterior b, H n (cutoff b i w) ∂stdGaussian E) =
      ∫ w in basisInterior b, (√(n:ℝ)/‖w‖)*⟪b i,w⟫ ∂stdGaussian E := by
  have hp : 0 < (n:ℝ) := by linarith
  have hc : ContinuousOn (H n) (band n) :=
    fun _ hx => (H_deriv hn hx).continuousAt.continuousWithinAt
  have h := row_integral b i hn hi (fun p => H n (cut n p.1))
    ((hc.comp_continuous (cut_cont n) (cut_mem hp)).comp continuous_fst)
  refine ⟨h.1,h.2.trans (Eq.trans ?_ (row_integral b i hn hi Prod.snd continuous_snd).2.symm)⟩
  apply integral_congr_ae
  filter_upwards with T
  rw [setIntegral_const,smul_eq_mul,H_slice hn]

/-- Coefficient conditional mean. The transverse length term is retained
before normalization, giving the tilted numerator `I` rather than `J`. -/
theorem L_row (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1) :
    IntegrableOn (fun w => L n (cutoff b i w)) (basisInterior b) (stdGaussian E) ∧
    (∫ w in basisInterior b, L n (cutoff b i w) ∂stdGaussian E) =
      ∫ w in basisInterior b, (√(n:ℝ)/‖w‖)*b.equivFun w i ∂stdGaussian E := by
  have hp : 0 < (n:ℝ) := by linarith
  have hc : ContinuousOn (L n) (band n) :=
    fun _ hx => (L_deriv hn hx).continuousAt.continuousWithinAt
  have h := row_integral b i hn hi (fun p => L n (cut n p.1))
    ((hc.comp_continuous (cut_cont n) (cut_mem hp)).comp continuous_fst)
  have h' := row_integral b i hn hi (fun p => coeff n p.1 p.2) (by unfold coeff rad; fun_prop)
  refine ⟨h.1,h.2.trans (Eq.trans ?_ (h'.2.symm.trans ?_))⟩
  · apply integral_congr_ae
    filter_upwards with T
    rw [setIntegral_const,smul_eq_mul,L_slice hn]
  apply setIntegral_congr_fun (open_basisInterior b).measurableSet
  intro w hw
  exact (freed_geometry b i hn hi (w := w) (fun j _ => hw j)).2.2.2

/-- Lift a conditional cap estimate on every slice to a chamber estimate.
The two arguments of `g` are the axial coordinate and the corresponding
basis coefficient on the sphere of radius `√n`. -/
theorem row_compare (hn : 3 < (n:ℝ)) (hi : ‖b i‖ = 1)
    (g : ℝ → ℝ → ℝ) (hg : Continuous (Function.uncurry g))
    (h : ℝ → ℝ) (hh : ContinuousOn h (band n))
    (hs : ∀ x ∈ band (n:ℝ),
      (∫ z in x..√(n:ℝ), g z (z-x*√(((n:ℝ)-z^2)/(n-x^2))) * f n (n-1) z) /
        q n (n-1) x ≤ h x) :
    IntegrableOn (fun w => g ((√(n:ℝ)/‖w‖)*⟪b i,w⟫)
      ((√(n:ℝ)/‖w‖)*b.equivFun w i)) (basisInterior b) (stdGaussian E) ∧
    IntegrableOn (fun w => h (cutoff b i w)) (basisInterior b) (stdGaussian E) ∧
    (∫ w in basisInterior b, g ((√(n:ℝ)/‖w‖)*⟪b i,w⟫)
      ((√(n:ℝ)/‖w‖)*b.equivFun w i) ∂stdGaussian E) ≤
      ∫ w in basisInterior b, h (cutoff b i w) ∂stdGaussian E := by
  have hp : 0 < (n:ℝ) := by linarith
  let G := fun p : ℝ × ℝ => g p.2 (coeff n p.1 p.2)
  let J := fun p : ℝ × ℝ => h (cut n p.1)
  have hG : Continuous G :=
    hg.comp (continuous_snd.prodMk (show Continuous (fun p : ℝ × ℝ => coeff n p.1 p.2) by
      unfold coeff rad
      fun_prop))
  have hJ : Continuous J := (hh.comp_continuous (cut_cont n) (cut_mem hp)).comp continuous_fst
  have he : (G ∘ pair b i) =ᵐ[(stdGaussian E).restrict (basisInterior b)]
      (fun w => g ((√(n:ℝ)/‖w‖)*⟪b i,w⟫) ((√(n:ℝ)/‖w‖)*b.equivFun w i)) := by
    filter_upwards [ae_restrict_mem (open_basisInterior b).measurableSet] with w hw
    exact congrArg (g (axial b i w)) (freed_geometry b i hn hi (w := w) (fun j _ => hw j)).2.2.2
  have ig := (row_integral b i hn hi G hG).1
  have ij := (row_integral b i hn hi J hJ).1
  refine ⟨Integrable.congr ig he,ij,?_⟩
  rw [← integral_congr_ae he,← sub_nonpos]
  change (∫ w in basisInterior b, G (pair b i w) ∂stdGaussian E) -
      (∫ w in basisInterior b, J (pair b i w) ∂stdGaussian E) ≤ 0
  rw [← integral_sub (show IntegrableOn (fun w => G (pair b i w)) _ _ from ig)
    (show IntegrableOn (fun w => J (pair b i w)) _ _ from ij),
    (row_integral b i hn hi _ (hG.fun_sub hJ)).2]
  apply integral_nonpos
  intro T
  let x := cut n T
  have hx := cut_mem hp T
  have hq := q_pos hp (by linarith : 2 < (n:ℝ)-1) hx
  have hf := f_cont (n:ℝ) (by linarith : 2 < (n:ℝ)-1)
  have h1 : Continuous (fun z => G (T,z)) := hG.comp (continuous_const.prodMk continuous_id')
  have h2 : (∫ z in x..√(n:ℝ), G (T,z)*f n (n-1) z) ≤ h x*q n (n-1) x := by
    apply le_trans _ ((div_le_iff₀ hq).mp (hs x hx))
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2.le]
    intro z hz
    have hr : 0 ≤ (n:ℝ)-z^2 := by
      nlinarith [sq_sqrt hp.le,mul_nonneg (sub_nonneg.mpr hz.2)
        (sub_nonneg.mpr (hx.1.le.trans hz.1))]
    dsimp only [G,x,coeff,rad]
    rw [sqrt_div hr,← mul_div_assoc,mul_div_right_comm,← rad,← rad,cut_slope hp T]
  dsimp only [Pi.zero_apply]
  rw [law_integral hn hx.1.le hx.2.le]
  apply div_nonpos_of_nonpos_of_nonneg _ (normalizer_pos hn).le
  change (∫ z in x..√(n:ℝ), (G (T,z)-h x)*f n (n-1) z) ≤ 0
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub ((h1.fun_mul hf).intervalIntegrable _ _)
    ((continuous_const.fun_mul hf).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  exact sub_nonpos.mpr h2

end SphericalCovering.SignedRow
