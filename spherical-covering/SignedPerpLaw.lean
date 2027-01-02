module

public import SignedPair

@[expose] public section

/-! # Disintegration of the perpendicular pair

All thresholds here are on the unit sphere. The axial Gaussian splits off
an independent transverse Gaussian. Its normalized direction is independent
of the radius, so the perpendicular pair is a scalar tail integral. -/

noncomputable section
namespace SphericalCovering.SignedPerpLaw
open Module MeasureTheory ProbabilityTheory Real Set SignedPair SignedTangent
open FrameProbability FrameProbability.Axial
open scoped ENNReal RealInnerProductSpace

variable {p : ℕ} {x t m : ℝ}

lemma normalizer (hm : 2 < m) : 0 < q 1 m (-1) := by
  unfold q
  rw [sqrt_one]
  have hx : 0 ∈ band 1 := by simp [band]
  apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ) < 1) (f_cont 1 hm).continuousOn _
    ⟨0,by simp,f_pos zero_lt_one hx⟩
  intro z hz
  apply rpow_nonneg
  unfold rad
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1.le)]

private lemma scale_q {N : ℝ} (hn : 0 < N) (m : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    q N m (√N*x) = (√N*N^((m-2)/2))*q 1 m x := by
  have hs := sqrt_pos_of_pos hn
  have he : (∫ y in x..1, f N m (√N*y)) = N^((m-2)/2)*q 1 m x := by
    rw [q,sqrt_one,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx.2]
    intro y hy
    have h : 0 ≤ rad 1 y := by
      unfold rad
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (sub_nonneg.mpr (hx.1.trans hy.1))]
    dsimp only [f]
    rw [show rad N (√N*y) = N*rad 1 y by rw [rad,rad,mul_pow,sq_sqrt hn.le]; ring,
      mul_rpow hn.le h]
  rw [intervalIntegral.integral_comp_mul_left _ hs.ne',smul_eq_mul,mul_one] at he
  rw [mul_assoc,← he,mul_inv_cancel_left₀ hs.ne']
  rfl

def dens (p : ℝ) (z : ℝ) := f 1 (p-1) z / q 1 (p-1) (-1)
def tail (p : ℝ) (z : ℝ) := q 1 (p-1) (min 1 (max (-1) z)) / q 1 (p-1) (-1)

private def law (p : ℝ) := (volume.restrict (Ioo (-1:ℝ) 1)).withDensity
  (fun x => ENNReal.ofReal (dens p x))

private lemma dens_cont {N : ℝ} (hn : 3 < N) : Continuous (dens N) :=
  (f_cont _ (by linarith : 2 < N-1)).div_const _

private lemma dens_nonneg {N : ℝ} (hn : 3 < N) (hx : x ∈ Ioo (-1:ℝ) 1) : 0 ≤ dens N x := by
  have hb : x ∈ band 1 := by simpa only [band,sqrt_one] using hx
  exact div_nonneg (f_pos zero_lt_one hb).le (normalizer (by linarith)).le

private lemma law_tail {N : ℝ} (hn : 3 < N) (x : ℝ) : (law N).real (Ici x) = tail N x := by
  let u := min 1 (max (-1) x)
  have hu : u ∈ Icc (-1:ℝ) 1 := ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have he : Ioi x ∩ Ioo (-1:ℝ) 1 = Ioo u 1 := by
    ext y
    simp only [mem_inter_iff,mem_Ioi,mem_Ioo,u,min_lt_iff,max_lt_iff]
    grind
  have hac : law N ≪ (volume : Measure ℝ) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  rw [measureReal_congr (hac.ae_le (Ioi_ae_eq_Ici (a := x)).symm),
    ← integral_indicator_one measurableSet_Ioi,integral_indicator measurableSet_Ioi,
    law,restrict_withDensity measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,he,
    integral_withDensity_eq_integral_toReal_smul (dens_cont hn).measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h : (∫ y in Ioo u 1, dens N y) = tail N x := by
    rw [tail,q,sqrt_one,intervalIntegral.integral_of_le hu.2,integral_Ioc_eq_integral_Ioo,← integral_div]
    rfl
  rw [← h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
  rw [ENNReal.toReal_ofReal (dens_nonneg hn ⟨hu.1.trans_lt hy.1,hy.2⟩),smul_eq_mul,Pi.one_apply,mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {b c : E}

private lemma coord_meas (b : E) : Measurable (coord b) := by
  unfold coord NormedSpace.normalize
  fun_prop

private lemma nz [Nontrivial E] : ∀ᵐ w ∂stdGaussian E, w ≠ 0 := by
  have ha : stdGaussian E ≪ (volume : Measure E) := by
    rw [gaussian_density]
    exact withDensity_absolutelyContinuous _ _
  exact ha.ae_le (show ∀ᵐ w : E ∂volume, w ≠ 0 by rw [ae_iff]; simp)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma dim (hp : finrank ℝ E = p) (hb : ‖b‖ = 1) :
    1 + finrank ℝ (ℝ ∙ b)ᗮ = p := by
  have h := (ℝ ∙ b).finrank_add_finrank_orthogonal
  rwa [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hb]; norm_num)),hp] at h

omit [MeasurableSpace E] [BorelSpace E] in
private lemma transverse_nt (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) :
    Nontrivial (ℝ ∙ b)ᗮ := by
  have h := dim hp hb
  have : 3 < p := by exact_mod_cast hn
  apply (Module.finrank_pos_iff (R := ℝ)).mp
  omega

private def axis (r z : ℝ) := z / √(r^2+z^2)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private lemma axis_coord (hb : ‖b‖ = 1) (w : (ℝ ∙ b)ᗮ) (z : ℝ) :
    coord b ((w:E)+z • b) = axis ‖w‖ z := by
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have h : ‖(w:E)+z • b‖ = √(‖w‖^2+z^2) := by
    rw [← sqrt_sq (norm_nonneg ((w:E)+z • b)),norm_add_sq_real,real_inner_smul_right,
      real_inner_comm b (w:E),ho,norm_smul,Real.norm_eq_abs,hb,mul_one,sq_abs]
    simp
  rw [coord,NormedSpace.normalize,real_inner_smul_right,h,inner_add_right,ho,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hb,one_pow,mul_one,zero_add,inv_mul_eq_div,axis]

private lemma axis_mem {r : ℝ} (hr : 0 < r) (z : ℝ) : axis r z ∈ Ioo (-1:ℝ) 1 := by
  have h : |z| < √(r^2+z^2) := (lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; nlinarith)
  apply abs_lt.mp
  rw [axis,abs_div,abs_of_nonneg (sqrt_nonneg _),div_lt_one (by positivity)]
  exact h

lemma zonal_support (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) :
    ∀ᵐ x ∂zonal b, x ∈ Ioo (-1:ℝ) 1 := by
  have : Nontrivial (ℝ ∙ b)ᗮ := transverse_nt hp hn hb
  have h := gaussian_split hb
  apply (ae_map_iff (coord_meas b).aemeasurable (p := fun x => x ∈ Ioo (-1:ℝ) 1)
    measurableSet_Ioo).mpr
  rw [← h.map_eq]
  apply (ae_map_iff h.measurable.aemeasurable (p := fun x => coord b x ∈ Ioo (-1:ℝ) 1)
    ((coord_meas b) measurableSet_Ioo)).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae nz] with w hw
  rw [axis_coord hb]
  exact axis_mem (norm_pos_iff.mpr hw) _

theorem zonal_tail_unit (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) (t : ℝ) :
    (zonal b).real (Ici t) = tail p t := by
  have h := zonal_support hp hn hb
  have hm : 2 < (p:ℝ)-1 := by linarith
  by_cases hlo : t ≤ -1
  · have he : Ici t =ᵐ[zonal b] univ := by
      filter_upwards [h] with z hz
      exact iff_of_true (hlo.trans hz.1.le) (mem_univ _)
    rw [measureReal_congr he,tail,max_eq_left hlo,min_eq_right (by norm_num : (-1:ℝ) ≤ 1),
      div_self (normalizer hm).ne',Measure.real_def,zonal,Measure.map_apply (coord_meas b)
        MeasurableSet.univ,preimage_univ,measure_univ,ENNReal.toReal_one]
  by_cases hhi : 1 ≤ t
  · have he : Ici t =ᵐ[zonal b] ∅ := by
      filter_upwards [h] with z hz
      exact iff_of_false (fun h => hz.2.not_ge (hhi.trans h)) id
    rw [measureReal_congr he,measureReal_empty,tail,min_eq_left (hhi.trans (le_max_right _ _)),q]
    simp
  have hr : 0 < (p:ℝ) := by linarith
  have hr' := sqrt_pos_of_pos hr
  have ht : √(p:ℝ)*t ∈ band p := by
    constructor <;> nlinarith
  have he := zonal_tail hn hp b hb ht
  rw [mul_div_cancel_left₀ _ hr'.ne',SignedCutoff.sphericalTail,
    scale_q hr _ ⟨(lt_of_not_ge hlo).le,(lt_of_not_ge hhi).le⟩,
    show -√(p:ℝ) = √(p:ℝ)*(-1) by ring,scale_q hr _ (by simp),
    mul_div_mul_left _ _ (by positivity)] at he
  rw [tail,max_eq_right (lt_of_not_ge hlo).le,min_eq_right (lt_of_not_ge hhi).le]
  exact he

private lemma zonal_law (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) :
    zonal b = law p := by
  have : IsFiniteMeasure (zonal b) := by unfold zonal; infer_instance
  have : IsFiniteMeasure (law p) := isFiniteMeasure_withDensity_ofReal
    (((dens_cont hn).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self).hasFiniteIntegral
  apply Measure.ext_of_Ici
  intro x
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← Measure.real_def,← Measure.real_def,zonal_tail_unit hp hn hb,law_tail hn]

theorem zonal_integral (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) (g : ℝ → ℝ) :
    (∫ x, g x ∂zonal b) = ∫ x in Ioo (-1:ℝ) 1, g x * dens p x := by
  rw [zonal_law hp hn hb,law,integral_withDensity_eq_integral_toReal_smul
    (dens_cont hn).measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  rw [ENNReal.toReal_ofReal (dens_nonneg hn hx),smul_eq_mul,mul_comm]

theorem zonal_restrict (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1)
    (ht : 0 ≤ t) (g : ℝ → ℝ) :
    (∫ x in Ici t, g x ∂zonal b) = ∫ x in Ioo t 1, g x * dens p x := by
  rw [← integral_indicator measurableSet_Ici,zonal_integral hp hn hb]
  have he : Ici t ∩ Ioo (-1:ℝ) 1 = Ico t 1 :=
    Set.ext fun x => ⟨fun hx => ⟨hx.1,hx.2.2⟩,fun hx =>
      ⟨hx.1,lt_of_lt_of_le (by linarith) hx.1,hx.2⟩⟩
  have hi : (fun x => (Ici t).indicator g x * dens p x) =
      (Ici t).indicator (fun x => g x * dens p x) := by
    funext x
    by_cases h : x ∈ Ici t <;> simp [h]
  rw [hi]
  rw [setIntegral_indicator measurableSet_Ici,inter_comm,he,integral_Ico_eq_integral_Ioc,
    integral_Ioc_eq_integral_Ioo]

lemma cap_eq (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) (t : ℝ) :
    (stdGaussian E).real (cap b t) = tail p t := by
  rw [← zonal_tail_unit hp hn hb,Measure.real_def,Measure.real_def,zonal,
    Measure.map_apply (coord_meas b) measurableSet_Ici]
  rfl

lemma side_eq (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) (ht : 0 < t) :
    (stdGaussian E).real (side b t) = 2 * tail p t := by
  have he : side b t = cap b t ∪ cap (-b) t := by
    ext x
    change t ≤ |coord b x| ↔ t ≤ coord b x ∨ t ≤ coord (-b) x
    rw [show |coord b x| = max (coord b x) (-coord b x) by rfl,le_max_iff,coord,coord,
      inner_neg_left]
  have hd : Disjoint (cap b t) (cap (-b) t) := by
    apply Set.disjoint_left.mpr
    intro x h h'
    change t ≤ ⟪-b,NormedSpace.normalize x⟫ at h'
    rw [inner_neg_left] at h'
    change t ≤ ⟪b,NormedSpace.normalize x⟫ at h
    linarith
  rw [he,measureReal_union hd (measurableSet_le measurable_const (coord_meas (-b))),
    cap_eq hp hn hb,cap_eq hp hn (show ‖-b‖ = 1 by rw [norm_neg,hb]),two_mul]

section Polar
open Metric
variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private abbrev Dir := sphere (0:F) 1
private def polar (z : Dir F × Radius) : F := z.2.val • z.1.val

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma unit_dir (u : Dir F) : ‖(u:F)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property

/-- Polar form of the transverse Gaussian with both factors normalized. -/
private lemma polar_law [Nontrivial F] :
    ∃ (σ : Measure (Dir F)) (ρ : Measure Radius), IsProbabilityMeasure σ ∧
      IsProbabilityMeasure ρ ∧ MeasurePreserving (polar F) (σ.prod ρ) (stdGaussian F) := by
  let σ := (volume : Measure F).toSphere
  let m := Measure.volumeIoiPow (finrank ℝ F-1)
  let d := fun r : Radius => axialDensity (finrank ℝ F) r.val
  have hd : Measurable d := by unfold d axialDensity; fun_prop
  have hp : MeasurePreserving (polar F) (σ.prod m) volume := by
    have he := MeasurePreserving.symm (homeomorphUnitSphereProd F).toMeasurableEquiv
      (volume : Measure F).measurePreserving_homeomorphUnitSphereProd
    have hv : MeasurePreserving (Subtype.val : ({0}ᶜ : Set F) → F)
        (volume.comap Subtype.val) volume := by
      refine ⟨measurable_subtype_coe,?_⟩
      rw [map_comap_subtype_coe (measurableSet_singleton _).compl,restrict_compl_singleton]
    convert hv.comp he using 1
    exact funext fun p => (homeomorphUnitSphereProd_symm_apply_coe F p).symm
  have hw : (σ.prod (m.withDensity d)).map (polar F) = stdGaussian F := by
    rw [prod_withDensity_right hd,gaussian_density]
    ext s hs
    rw [Measure.map_apply hp.measurable hs,withDensity_apply _ (hp.measurable hs),
      withDensity_apply _ hs,← hp.map_eq,setLIntegral_map hs
        (show Measurable (fun x : F => axialDensity (finrank ℝ F) ‖x‖) by
          unfold axialDensity; fun_prop) hp.measurable]
    apply lintegral_congr
    intro p
    simp only [polar,norm_smul,Real.norm_eq_abs,abs_of_pos p.2.property,unit_dir,mul_one,d]
  have hσ : σ univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero volume)
  have hfin : σ univ ≠ ∞ := measure_ne_top _ _
  have hm := congrArg (fun μ : Measure F => μ univ) hw
  simp only [Measure.map_apply hp.measurable MeasurableSet.univ,preimage_univ,measure_univ] at hm
  rw [← univ_prod_univ,Measure.prod_prod] at hm
  refine ⟨(σ univ)⁻¹ • σ,σ univ • m.withDensity d,⟨?_⟩,⟨?_⟩,hp.measurable,?_⟩
  · exact ENNReal.inv_mul_cancel hσ hfin
  · exact hm
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,ENNReal.inv_mul_cancel hσ hfin,
    one_smul,hw]

private lemma polar_side {σ : Measure (Dir F)} {ρ : Measure Radius} [IsProbabilityMeasure ρ]
    (hp : MeasurePreserving (polar F) (σ.prod ρ) (stdGaussian F)) (u : F) (s : ℝ) :
    σ.real {w | s ≤ |⟪u,(w:F)⟫|} = (stdGaussian F).real (side u s) := by
  have hs : MeasurableSet (side u s) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (coord_meas u))
  have he : polar F ⁻¹' side u s = {w : Dir F | s ≤ |⟪u,(w:F)⟫|} ×ˢ univ := by
    ext p
    change s ≤ |coord u (polar F p)| ↔ s ≤ |⟪u,(p.1:F)⟫| ∧ p.2 ∈ univ
    rw [coord,polar,NormedSpace.normalize_smul_of_pos p.2.property,
      NormedSpace.normalize_eq_self_of_norm_eq_one (unit_dir _ _),and_iff_left (mem_univ _)]
  rw [Measure.real_def,Measure.real_def,← hp.map_eq,Measure.map_apply hp.measurable hs,he,
    Measure.prod_prod,measure_univ,mul_one]
end Polar

private lemma half_event (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1)
    (A : Set E) (ha : MeasurableSet A) (he : ∀ x, -x ∈ A ↔ x ∈ A) :
    (stdGaussian E).real (A ∩ cap b 0) = (stdGaussian E).real A / 2 := by
  have hac : zonal b ≪ (volume : Measure ℝ) := by
    rw [zonal_law hp hn hb]
    exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hzero : ∀ᵐ x ∂stdGaussian E, coord b x ≠ 0 :=
    ae_of_ae_map (coord_meas b).aemeasurable
      (hac.ae_le (show ∀ᵐ z : ℝ ∂volume, z ≠ 0 by rw [ae_iff]; simp))
  let e := LinearIsometryEquiv.neg ℝ (E := E)
  have hm : MeasurableSet (cap b 0) := measurableSet_le measurable_const (coord_meas _)
  have hneg : A \ cap b 0 =ᵐ[stdGaussian E] e ⁻¹' (A ∩ cap b 0) := by
    filter_upwards [hzero] with x hx
    change x ∈ A ∧ ¬ 0 ≤ coord b x ↔ -x ∈ A ∧ 0 ≤ coord b (-x)
    rw [he,show coord b (-x) = -coord b x by simp [coord,NormedSpace.normalize],
      not_le,neg_nonneg,lt_iff_le_and_ne,and_iff_left hx]
  have h := measureReal_inter_add_sdiff (μ := stdGaussian E) (s := A) hm
  have h' : (stdGaussian E).real (A \ cap b 0) = (stdGaussian E).real (A ∩ cap b 0) := by
    rw [measureReal_congr hneg,Measure.real_def,← Measure.map_apply e.continuous.measurable
      (ha.inter hm),stdGaussian_map]; rfl
  linarith

theorem half_side (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) (c : E) (s : ℝ) :
    (stdGaussian E).real (side c s ∩ cap b 0) = (stdGaussian E).real (side c s) / 2 :=
  half_event hp hn hb _ (measurableSet_le measurable_const
    (continuous_abs.measurable.comp (coord_meas c))) (fun z => by simp [side,coord,NormedSpace.normalize])

theorem half_mass (hp : finrank ℝ E = p) (hn : 3 < (p:ℝ)) (hb : ‖b‖ = 1) :
    (∫ x in Ioo (0:ℝ) 1, dens p x) = 1/2 := by
  have h := half_event hp hn hb univ MeasurableSet.univ (by simp)
  rw [univ_inter,probReal_univ,cap_eq hp hn hb] at h
  have hu := zonal_restrict hp hn hb (le_refl (0:ℝ)) (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one,one_mul,zonal_tail_unit hp hn hb,h] at hu
  exact hu.symm

private lemma axis_rad {r : ℝ} (hr : 0 < r) (z : ℝ) :
    √(1-axis r z^2) = r/√(r^2+z^2) := by
  have he : 1-axis r z^2 = r^2/(r^2+z^2) := by
    rw [axis,div_pow,sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he,sqrt_div (sq_nonneg _),sqrt_sq hr.le]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Fix the axial normal and the transverse radius. The only randomness
left in the perpendicular cap is the transverse unit direction. -/
private lemma coord_perp (hb : ‖b‖ = 1) (c : (ℝ ∙ b)ᗮ) (d : Dir (ℝ ∙ b)ᗮ)
    (r : Radius) (z : ℝ) :
    coord (c:E) ((polar (ℝ ∙ b)ᗮ (d,r) : E)+z • b) =
      √(1-axis r.val z^2)*⟪c,d.val⟫ := by
  let w := polar _ (d,r)
  have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  have hc := Submodule.mem_orthogonal_singleton_iff_inner_left.mp c.property
  have hw : ‖w‖ = r.val := by
    rw [show w = r.val • d.val from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos r.property,
      unit_dir _ d,mul_one]
  have he : ‖(w:E)+z • b‖ = √(r.val^2+z^2) := by
    rw [← sqrt_sq (norm_nonneg ((w:E)+z • b)),norm_add_sq_real,real_inner_smul_right,
      real_inner_comm b (w:E),ho,norm_smul,Real.norm_eq_abs,hb,mul_one,sq_abs,
      show ‖(w:E)‖ = r.val from hw]
    simp
  change coord (c:E) ((w:E)+z • b) = _
  rw [coord,NormedSpace.normalize,real_inner_smul_right,he,inner_add_right,
    real_inner_smul_right,hc,mul_zero,add_zero,axis_rad r.property,
    show ⟪(c:E),(w:E)⟫ = r.val*⟪c,d.val⟫ from real_inner_smul_right c d.val r.val]
  ring

private def slice (p : ℝ) (s x : ℝ) :=
  2*(q 1 (p-2) (min 1 (s/√(1-x^2))) / q 1 (p-2) (-1))

private lemma slice_meas (hn : 4 < (p:ℝ)) (s : ℝ) : Measurable (slice p s) := by
  have h := q_cont 1 (by linarith : 2 < (p:ℝ)-2)
  unfold slice
  fun_prop

theorem perp (hp : finrank ℝ E = p) (hn : 4 < (p:ℝ)) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (ho : ⟪b,c⟫ = 0) {s : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    (stdGaussian E).real (side c s ∩ cap b t) =
      ∫ x in Ioo t 1, (2*(q 1 (p-2) (min 1 (s/√(1-x^2))) / q 1 (p-2) (-1))) *
        dens p x := by
  let K := (ℝ ∙ b)ᗮ
  let C : K := ⟨c,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ho⟩
  have hn' : 3 < (p:ℝ) := by linarith
  have : Nontrivial K := transverse_nt hp hn' hb
  have hdim : (finrank ℝ K:ℝ) = (p:ℝ)-1 := by
    have h : 1+(finrank ℝ K:ℝ) = p := by exact_mod_cast dim hp hb
    linarith
  have hk : 3 < (finrank ℝ K:ℝ) := by linarith
  obtain ⟨σ,ρ,hσ,hρ,hpol⟩ := polar_law K
  let μ := ρ.prod (gaussianReal 0 1)
  let A := fun z : Dir K × Radius × ℝ => (polar K (z.1,z.2.1) : E) + z.2.2 • b
  have hA : MeasurePreserving A (σ.prod μ) (stdGaussian E) :=
    (gaussian_split hb).comp ((hpol.prod (MeasurePreserving.id (gaussianReal 0 1))).comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc
        (measurePreserving_prodAssoc σ ρ (gaussianReal 0 1))))
  let B := fun z : Radius × ℝ => axis z.1.val z.2
  have hm : Measurable B := by unfold B axis; fun_prop
  have hcoord (z : Dir K × Radius × ℝ) : coord b (A z) = B z.2 := by
    unfold A
    rw [axis_coord hb]
    simp only [polar,norm_smul,Real.norm_eq_abs,abs_of_pos z.2.1.property,unit_dir,mul_one,B]
  have hmap : zonal b = μ.map B := by
    rw [zonal,← hA.map_eq,Measure.map_map (coord_meas _) hA.measurable,
      show coord b ∘ A = B ∘ Prod.snd from funext hcoord,← Measure.map_map hm measurable_snd,
      Measure.map_snd_prod,measure_univ,one_smul]
  let U := side c s ∩ cap b t
  have hu : MeasurableSet U :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp (coord_meas c))).inter
      (measurableSet_le measurable_const (coord_meas b))
  have he (z : Radius × ℝ) :
      (∫ w, U.indicator (1 : E → ℝ) (A (w,z)) ∂σ) =
        (Ici t).indicator (slice p s) (B z) := by
    by_cases hz : t ≤ B z
    · have hrad : 0 < √(1-B z^2) := by
        unfold B
        rw [axis_rad z.1.property]
        exact div_pos z.1.property (sqrt_pos_of_pos
          (add_pos_of_pos_of_nonneg (sq_pos_of_pos z.1.property) (sq_nonneg _)))
      let v := s/√(1-B z^2)
      have hv : 0 < v := div_pos hs hrad
      have htest : (fun w => U.indicator (1 : E → ℝ) (A (w,z))) =
          {w : Dir K | v ≤ |⟪C,w.val⟫|}.indicator (1 : Dir K → ℝ) := by
        funext w
        have hiff : A (w,z) ∈ U ↔ v ≤ |⟪C,w.val⟫| := by
          change s ≤ |coord (C:E) (A (w,z))| ∧ t ≤ coord b (A (w,z)) ↔ _
          rw [hcoord,and_iff_left hz,show coord (C:E) (A (w,z)) =
            √(1-B z^2)*⟪C,w.val⟫ from coord_perp hb C w z.1 z.2,abs_mul,abs_of_pos hrad,
            mul_comm,← div_le_iff₀ hrad]
        simp only [indicator,hiff,mem_ofPred_eq,Pi.one_apply]
      have hmeas : MeasurableSet {w : Dir K | v ≤ |⟪C,w.val⟫|} :=
        measurableSet_le measurable_const (show Measurable (fun w : Dir K => |⟪C,w.val⟫|) by
          fun_prop)
      rw [htest,integral_indicator_one hmeas,polar_side K hpol,
        side_eq (p := finrank ℝ K) rfl hk (show ‖C‖ = 1 from hc) hv,
        indicator_of_mem (show B z ∈ Ici t from hz),tail,hdim,max_eq_right (by linarith : -1 ≤ v),
        show (p:ℝ)-1-1 = p-2 by ring]
      rfl
    rw [indicator_of_notMem (show B z ∉ Ici t from hz)]
    apply integral_eq_zero_of_ae
    filter_upwards with w
    apply indicator_of_notMem
    intro h
    have h' : t ≤ coord b (A (w,z)) := h.2
    rw [hcoord] at h'
    exact hz h'
  have hi : Integrable (fun z => U.indicator (1 : E → ℝ) (A z)) (σ.prod μ) :=
    (integrable_const (1:ℝ)).indicator (hA.measurable hu)
  change (stdGaussian E).real U = ∫ x in Ioo t 1, slice p s x * dens p x
  rw [← zonal_restrict hp hn' hb ht,← integral_indicator_one hu,← hA.map_eq,
    integral_map hA.measurable.aemeasurable
      (show Measurable (U.indicator (1 : E → ℝ)) from measurable_const.indicator hu).aestronglyMeasurable,
    integral_prod_symm _ hi,hmap,← integral_indicator measurableSet_Ici,
    integral_map hm.aemeasurable ((slice_meas hn s).indicator measurableSet_Ici).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall he)

end SphericalCovering.SignedPerpLaw
