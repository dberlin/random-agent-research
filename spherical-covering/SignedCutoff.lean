module

public import FrameAxial
public import SignedTangent
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import AngularExit

@[expose] public section

/-! # The physical cutoff of a Gaussian completion

For slope `T`, average the standard normal tail at `T * ‖w‖` over the
transverse Gaussian. Differentiating this integral and then dilating the
transverse space gives exactly the derivative of the spherical tail, up
to a constant independent of `T`. Both endpoints fix the normalization.
-/

noncomputable section
namespace SphericalCovering.SignedCutoff
open FrameProbability FrameProbability.Axial SignedTangent MeasureTheory ProbabilityTheory
open Module Real Set Filter
open scoped Topology ENNReal RealInnerProductSpace

def cut (N T : ℝ) := √N*T / √(1+T^2)

def sphericalTail (N x : ℝ) := q N (N-1) x / q N (N-1) (-√N)

variable {N T t : ℝ}

lemma cut_rad (hN : 0 < N) (T : ℝ) : rad N (cut N T) = N/(1+T^2) := by
  rw [rad,cut,div_pow,mul_pow,sq_sqrt hN.le,sq_sqrt (by positivity)]
  field_simp
  ring

lemma cut_mem (hN : 0 < N) (T : ℝ) : cut N T ∈ band N := by
  have h : 0 < rad N (cut N T) := (cut_rad hN T).symm ▸ div_pos hN (by positivity)
  rw [rad,sub_pos] at h
  exact abs_lt.mp ((Real.lt_sqrt (abs_nonneg _)).mpr (by rw [sq_abs]; exact h))

lemma cut_inverse (hN : 0 < N) (ht : t ∈ band N) : cut N (t/√(rad N t)) = t := by
  have hr := rad_pos hN ht
  have he : 1+(t/√(rad N t))^2 = N/rad N t := by
    rw [div_pow,sq_sqrt hr.le]
    field_simp
    unfold rad
    ring
  rw [cut,he,sqrt_div hN.le]
  have := sqrt_pos_of_pos hr
  field_simp

lemma cut_slope (hN : 0 < N) (T : ℝ) : cut N T / √(rad N (cut N T)) = T := by
  rw [cut_rad hN T,sqrt_div hN.le,cut]
  field_simp

lemma cut_deriv (N T : ℝ) : HasDerivAt (cut N) (√N / √(1+T^2)^3) T := by
  have h : 0 < 1+T^2 := by positivity
  have hs := sqrt_pos_of_pos h
  have dt := hasDerivAt_id' T
  refine ((dt.const_mul (√N)).fun_div (((dt.fun_pow 2).const_add 1).sqrt h.ne') hs.ne').congr_deriv ?_
  norm_num
  field_simp
  rw [sq_sqrt h.le]
  ring

lemma cut_strict (hN : 0 < N) : StrictMono (cut N) := by
  apply strictMono_of_deriv_pos
  intro u
  rw [(cut_deriv N u).deriv]
  positivity

private lemma cut_top (N : ℝ) : Tendsto (cut N) atTop (𝓝 (√N)) := by
  have h : Tendsto (fun u : ℝ => √(1+(u⁻¹)^2)) atTop (𝓝 1) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_add 1 |>.sqrt
  have he : Tendsto (fun u : ℝ => √N / √(1+(u⁻¹)^2)) atTop (𝓝 (√N)) := by
    have h' := (tendsto_const_nhds (x := √N)).div h one_ne_zero
    rw [div_one] at h'
    exact h'
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hs : 1+(u⁻¹)^2 = (1+u^2)/u^2 := by field_simp; ring
  rw [cut,hs,sqrt_div (by positivity),sqrt_sq hu.le]
  field_simp

private lemma cut_bot (N : ℝ) : Tendsto (fun u => cut N (-u)) atTop (𝓝 (-√N)) := by
  apply (cut_top N).neg.congr'
  exact Eventually.of_forall fun u => by simp [cut,neg_div]

private def factor (N : ℝ) := √N * N ^ ((N-1-2)/2)

private lemma q_cut_deriv {n : ℕ} (hn : 3 < (n:ℝ)) (T : ℝ) :
    HasDerivAt (fun u => q n (n-1) (cut n u)) (-factor n / √(1+T^2)^n) T := by
  have hp : 0 < (n:ℝ) := by linarith
  have hs : 0 < 1+T^2 := by positivity
  let r := √(1+T^2)
  have hr : 0 < r := sqrt_pos_of_pos hs
  have he : (1+T^2) ^ (((n:ℝ)-1-2)/2) = r^n/r^3 := by
    rw [← sq_sqrt hs.le,← rpow_two,← rpow_mul hr.le,
      show (2:ℝ)*((n-1-2)/2) = (n:ℝ)-3 by ring,rpow_sub hr,rpow_natCast]
    norm_cast
  refine ((q_deriv n (cut n T) (by linarith : 2 < (n:ℝ)-1)).comp T
    (cut_deriv n T)).congr_deriv ?_
  rw [f,cut_rad hp T,div_rpow hp.le hs.le,he,factor]
  change -(_ / (r^n/r^3)) * (√(n:ℝ)/r^3) = _ / r^n
  field_simp

def normalTail (z : ℝ) := (gaussianReal 0 1).real (Ioi z)

private lemma normalTail_integral (z : ℝ) :
    normalTail z = ∫ y in Ioi z, gaussianPDFReal 0 1 y := by
  rw [normalTail,Measure.real_def,gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

private lemma normalTail_deriv (z : ℝ) : HasDerivAt normalTail (-gaussianPDFReal 0 1 z) z := by
  have hc : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
  have he : normalTail = fun u => (∫ y in u..z, gaussianPDFReal 0 1 y) + normalTail z := by
    funext u
    rw [← sub_eq_iff_eq_add,normalTail_integral,normalTail_integral]
    exact intervalIntegral.integral_Ioi_sub_Ioi' (integrable_gaussianPDFReal _ _).integrableOn
      (integrable_gaussianPDFReal _ _).integrableOn
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const _

private lemma normalTail_cont : Continuous normalTail :=
  continuous_iff_continuousAt.mpr fun z => (normalTail_deriv z).continuousAt

private lemma normalTail_bound (z : ℝ) : ‖normalTail z‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (show 0 ≤ normalTail z from measureReal_nonneg)]
  exact measureReal_le_one

private lemma normalTail_limits : Tendsto normalTail atTop (𝓝 0) ∧ Tendsto normalTail atBot (𝓝 1) := by
  constructor
  · simp_rw [show normalTail = _ from funext normalTail_integral]
    exact tendsto_integral_Ioi_zero tendsto_id
  have h : Tendsto (fun z : ℝ => ∫ y in Iic z, gaussianPDFReal 0 1 y) atBot (𝓝 0) :=
    tendsto_integral_Iic_zero tendsto_id
  have he : normalTail = fun z => 1-(∫ y in Iic z, gaussianPDFReal 0 1 y) := by
    funext z
    rw [normalTail_integral,eq_sub_iff_add_eq,add_comm,← compl_Iic,
      integral_add_compl measurableSet_Iic (integrable_gaussianPDFReal _ _),
      integral_gaussianPDFReal_eq_one _ one_ne_zero]
  rw [he]
  simpa using h.const_sub 1

variable (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def ratioTail (T : ℝ) := ∫ w : F, normalTail (T*‖w‖) ∂stdGaussian F

private lemma norm_ae_pos [Nontrivial F] : ∀ᵐ w ∂stdGaussian F, 0 < ‖w‖ := by
  have h : stdGaussian F ≪ (volume : Measure F) := by
    rw [gaussian_density]
    exact withDensity_absolutelyContinuous _ _
  refine h.ae_le (show ∀ᵐ w : F ∂volume, 0 < ‖w‖ from ?_)
  rw [ae_iff]
  simp

private lemma ratioTail_limits [Nontrivial F] :
    Tendsto (ratioTail F) atTop (𝓝 0) ∧ Tendsto (fun u => ratioTail F (-u)) atTop (𝓝 1) := by
  have aux (g : ℝ → ℝ) (a : ℝ)
      (h : ∀ s : ℝ, 0 < s → Tendsto (fun u => normalTail (g u*s)) atTop (𝓝 a)) :
      Tendsto (fun u => ratioTail F (g u)) atTop (𝓝 a) := by
    have he : (∫ _ : F, a ∂stdGaussian F) = a := by simp
    rw [← he]
    apply tendsto_integral_filter_of_dominated_convergence (μ := stdGaussian F)
      (F := fun u w => normalTail (g u*‖w‖)) (fun _ => 1)
    · exact Eventually.of_forall fun _ =>
        (normalTail_cont.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => normalTail_bound _
    · exact integrable_const _
    exact (norm_ae_pos F).mono fun w hw => h _ hw
  exact ⟨aux id 0 fun _ hs => normalTail_limits.1.comp (tendsto_id.atTop_mul_const hs),
    aux Neg.neg 1 fun _ hs => by
      simpa only [neg_mul,Function.comp_def,id] using normalTail_limits.2.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hs))⟩

private def slopeIntegrand (T : ℝ) (w : F) := -gaussianPDFReal 0 1 (T*‖w‖)*‖w‖

private lemma ratioTail_deriv (T : ℝ) :
    HasDerivAt (ratioTail F) (∫ w, slopeIntegrand F T w ∂stdGaussian F) T := by
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun w : F => normalTail (t*‖w‖)) (stdGaussian F) :=
    (normalTail_cont.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
  have hi : Integrable (fun w : F => normalTail (T*‖w‖)) (stdGaussian F) :=
    (integrable_const (1:ℝ)).mono' (hmeas T) (Eventually.of_forall fun _ => normalTail_bound _)
  have hn : Integrable (fun w : F => ‖w‖) (stdGaussian F) :=
    (IsGaussian.integrable_id (μ := stdGaussian F)).norm
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t w => normalTail (t*‖w‖)) (F' := slopeIntegrand F) (s := univ) univ_mem
    (Eventually.of_forall hmeas) hi ?_ ?_ (hn.const_mul (√(2*π))⁻¹) ?_).2
  · unfold slopeIntegrand gaussianPDFReal
    fun_prop
  · filter_upwards with w t _
    rw [slopeIntegrand,norm_mul,norm_neg,Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      norm_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  · filter_upwards with w t _
    have h := (normalTail_deriv (t*‖w‖)).comp t ((hasDerivAt_id' t).mul_const ‖w‖)
    rw [one_mul] at h
    exact h

private def rate := ∫ w, -slopeIntegrand F 0 w ∂stdGaussian F

private lemma ratioTail_deriv_scaled {n : ℕ} (hd : finrank ℝ F + 1 = n) (T : ℝ) :
    HasDerivAt (ratioTail F) (-rate F / √(1+T^2)^n) T := by
  let r := √(1+T^2)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r^2 = 1+T^2 := sq_sqrt (by positivity)
  let d := fun w : F => axialDensity (finrank ℝ F) ‖w‖
  have hm : Measurable d := by unfold d axialDensity; fun_prop
  have hf : ∀ᵐ w ∂volume, d w < ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let g := fun w : F => (d w).toReal * slopeIntegrand F 0 w
  have he (w : F) : (d w).toReal * slopeIntegrand F T w = g (r • w) / r := by
    unfold g d axialDensity slopeIntegrand gaussianPDFReal
    rw [norm_smul,Real.norm_of_nonneg hr.le,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [NNReal.coe_one,mul_one,sub_zero,zero_mul,zero_pow (by decide : 2 ≠ 0),
      neg_zero,zero_div,exp_zero]
    rw [show -(1/2 : ℝ)*(r*‖w‖)^2 = -(1/2 : ℝ)*‖w‖^2 + -(T*‖w‖)^2/2 by
      rw [mul_pow,hr2]; ring,exp_add]
    field_simp
  refine (ratioTail_deriv F T).congr_deriv ?_
  rw [rate,integral_neg,neg_neg,gaussian_density,
    integral_withDensity_eq_integral_toReal_smul hm hf,
    integral_withDensity_eq_integral_toReal_smul hm hf]
  change (∫ w, (d w).toReal * slopeIntegrand F T w) = (∫ w, g w) / r^n
  simp_rw [he]
  rw [integral_div,Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le),
    smul_eq_mul,← hd,pow_succ]
  field_simp

variable {n : ℕ}

theorem ratioTail_eq [Nontrivial F] (hn : 3 < (n:ℝ)) (hd : finrank ℝ F + 1 = n) (T : ℝ) :
    ratioTail F T = sphericalTail n (cut n T) := by
  let Q := fun u => q n (n-1) (cut n u)
  let G := fun u => factor n * ratioTail F u - rate F * Q u
  have hg (u : ℝ) : HasDerivAt G 0 u := by
    refine (((ratioTail_deriv_scaled F hd u).const_mul (factor n)).sub
      ((q_cut_deriv hn u).const_mul (rate F))).congr_deriv ?_
    ring
  have hc (u v : ℝ) : G u = G v :=
    is_const_of_deriv_eq_zero (fun z => (hg z).differentiableAt) (fun z => (hg z).deriv) u v
  have hq := q_cont n (show 2 < (n:ℝ)-1 by linarith)
  obtain ⟨ht,hb⟩ := ratioTail_limits F
  have htop : Tendsto Q atTop (𝓝 0) := by
    simpa only [q,intervalIntegral.integral_same,Function.comp_def,Q] using
      (hq.tendsto _).comp (cut_top n)
  have hzero (u : ℝ) : G u = 0 := by
    have h := (ht.const_mul (factor n)).sub (htop.const_mul (rate F))
    rw [mul_zero,mul_zero,sub_zero] at h
    exact tendsto_nhds_unique tendsto_const_nhds (show Tendsto (fun _ : ℝ => G u) atTop (𝓝 0)
      from h.congr' (Eventually.of_forall fun v => hc v u))
  have hbot := (hb.const_mul (factor n)).sub (((hq.tendsto _).comp (cut_bot n)).const_mul (rate F))
  have hnorm : factor n = rate F * q n (n-1) (-√(n:ℝ)) := by
    rw [mul_one] at hbot
    apply sub_eq_zero.mp
    exact tendsto_nhds_unique (hbot.congr' (f₂ := fun _ => (0:ℝ))
      (Eventually.of_forall fun v => hzero (-v))) tendsto_const_nhds
  have hp : 0 < (n:ℝ) := by linarith
  have hpos : 0 < factor n := by unfold factor; positivity
  have hnz := mul_ne_zero_iff.mp (hnorm ▸ hpos.ne' :
    rate F * q n (n-1) (-√(n:ℝ)) ≠ 0)
  rw [sphericalTail,eq_div_iff hnz.2]
  apply mul_left_cancel₀ hnz.1
  rw [mul_left_comm,← hnorm,mul_comm]
  exact sub_eq_zero.mp (hzero T)

private lemma radius_map [Nontrivial F] :
    (gaussianRadius F).map Subtype.val = (stdGaussian F).map norm := by
  rw [gaussianRadius,map_comap_subtype_coe measurableSet_Ioi,
    Measure.restrict_eq_self_of_ae_mem]
  exact (ae_map_iff measurable_norm.aemeasurable measurableSet_Ioi).mpr (norm_ae_pos F)

private lemma integral_slices {A : Type*} [MeasurableSpace A] (μ : Measure A)
    {s : Set (A × ℝ)} (hs : MeasurableSet s) :
    (μ.prod (gaussianReal 0 1)).real s =
      ∫ w, (gaussianReal 0 1).real (Prod.mk w ⁻¹' s) ∂μ := by
  rw [Measure.real_def,Measure.prod_apply hs]
  exact (integral_toReal (measurable_measure_prodMk_left hs).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma transverse_dim (hd : finrank ℝ E = n) {u : E} (hu : ‖u‖ = 1) :
    finrank ℝ (ℝ ∙ u)ᗮ + 1 = n := by
  have hz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have h := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hz,hd,add_comm] at h
  exact h

omit [MeasurableSpace F] [BorelSpace F] in
private lemma nontrivial_transverse (hn : 3 < (n:ℝ)) (hd : finrank ℝ F + 1 = n) :
    Nontrivial F := by
  apply (Module.finrank_pos_iff (R := ℝ)).mp
  have : 3 < n := by exact_mod_cast hn
  omega

def slopeAt (b : Basis (Fin n) ℝ E) (i : Fin n) (w : E) :=
  -b.equivFun (direction (b i) w) i

def cutoff (b : Basis (Fin n) ℝ E) (i : Fin n) (w : E) := cut n (slopeAt b i w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cutoff_mem (b : Basis (Fin n) ℝ E) (i : Fin n) (w : E) : cutoff b i w ∈ band n :=
  cut_mem (by exact_mod_cast Nat.zero_lt_of_lt i.isLt) _

theorem gaussianCompletion_eq (hn : 3 < (n:ℝ)) (b : Basis (Fin n) ℝ E) (i : Fin n)
    (hu : ‖b i‖ = 1) (w : E) :
    gaussianCompletion b i w = sphericalTail n (cutoff b i w) := by
  let K := (ℝ ∙ b i)ᗮ
  have hd := transverse_dim (n := n) (by rw [finrank_eq_card_basis b,Fintype.card_fin]) hu
  have : Nontrivial K := nontrivial_transverse K hn hd
  let y := direction (b i) w
  let T := slopeAt b i w
  have hc : Continuous (fun p : Radius × ℝ => p.1.val * b.equivFun y i + p.2) := by fun_prop
  have hs : MeasurableSet (window b i y) := (isOpen_lt continuous_const hc).measurableSet
  have he (r : Radius) : Prod.mk r ⁻¹' window b i y = Ioi (T*r.val) := by
    ext z
    change 0 < r.val * b.equivFun y i + z ↔ -b.equivFun y i*r.val < z
    rw [neg_mul,mul_comm (b.equivFun y i),add_comm,neg_lt_iff_pos_add]
  have hm : AEStronglyMeasurable (fun z => normalTail (T*z)) ((stdGaussian K).map norm) :=
    (normalTail_cont.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
  change ((gaussianRadius K).prod (gaussianReal 0 1)).real (window b i y) =
    sphericalTail n (cut n T)
  rw [integral_slices _ hs,← ratioTail_eq K hn hd]
  simp_rw [he]
  change (∫ r, normalTail (T*r.val) ∂gaussianRadius K) =
    ∫ x : K, normalTail (T*‖x‖) ∂stdGaussian K
  rw [← integral_map measurable_norm.aemeasurable hm,← radius_map K]
  exact (integral_map measurable_subtype_coe.aemeasurable (by rwa [radius_map K])).symm

private lemma cap_iff {a : ℝ} (ha : 0 < a) (hN : 0 < N) (u z : ℝ) :
    cut N u / √N * √(a^2+z^2) ≤ z ↔ u*a ≤ z := by
  have hs : 0 < a^2+z^2 := by positivity
  have hz : cut N (z/a) = √N*z / √(a^2+z^2) := by
    rw [cut,show 1+(z/a)^2 = (a^2+z^2)/a^2 by field_simp,
      sqrt_div hs.le,sqrt_sq ha.le]
    field_simp
  rw [← le_div_iff₀ (sqrt_pos_of_pos hs),div_le_div_iff₀ (sqrt_pos_of_pos hN)
    (sqrt_pos_of_pos hs),← le_div_iff₀ (sqrt_pos_of_pos hs),mul_comm z,← hz,
    (cut_strict hN).le_iff_le,le_div_iff₀ ha]

theorem gaussian_hit (hn : 3 < (n:ℝ)) (hd : finrank ℝ E = n) {u : E} (hu : ‖u‖ = 1)
    (ht : t ∈ band n) :
    (stdGaussian E).real (hit (t/√(n:ℝ)) u) = sphericalTail n t := by
  let K := (ℝ ∙ u)ᗮ
  have hd' := transverse_dim hd hu
  have : Nontrivial K := nontrivial_transverse K hn hd'
  let A := fun p : K × ℝ => (p.1 : E) + p.2 • u
  have hA := gaussian_split hu
  let T := t/√(rad n t)
  have hp : 0 < (n:ℝ) := by linarith
  have ht' : cut n T = t := cut_inverse hp ht
  have hs := hit_measurable (t/√(n:ℝ)) u
  rw [Measure.real_def,← hA.map_eq,Measure.map_apply hA.measurable hs,← Measure.real_def,
    integral_slices _ (hA.measurable hs)]
  conv_rhs => rw [← ht',← ratioTail_eq K hn hd']
  apply integral_congr_ae
  filter_upwards [norm_ae_pos K] with w hw
  have he : Prod.mk w ⁻¹' (A ⁻¹' hit (t/√(n:ℝ)) u) = Ici (T*‖w‖) := by
    ext z
    have ho : ⟪u,(w:E)⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
    have hnorm : ‖(w:E)+z • u‖ = √(‖w‖^2+z^2) := by
      rw [← sqrt_sq (norm_nonneg ((w:E)+z • u)),norm_add_sq_real,real_inner_smul_right,
        real_inner_comm,ho,norm_smul,Real.norm_eq_abs,hu,mul_one,sq_abs]
      simp
    change t/√(n:ℝ) * ‖(w:E)+z • u‖ ≤ ⟪u,(w:E)+z • u⟫ ↔ T*‖w‖ ≤ z
    rw [hnorm,inner_add_right,ho,real_inner_smul_right,real_inner_self_eq_norm_sq,
      hu,one_pow,mul_one,zero_add,← ht']
    exact cap_iff hw hp T z
  change (gaussianReal 0 1).real (Prod.mk w ⁻¹' (A ⁻¹' hit (t/√(n:ℝ)) u)) =
    normalTail (T*‖w‖)
  rw [he,normalTail]
  exact measureReal_congr ((gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le
    Ioi_ae_eq_Ici.symm)

theorem normalizer_pos (hn : 3 < N) : 0 < q N (N-1) (-√N) := by
  have hp : 0 < N := by linarith
  have hs := sqrt_pos_of_pos hp
  have hm : 2 < N-1 := by linarith
  apply intervalIntegral.integral_pos (neg_lt_self hs) (f_cont N hm).continuousOn _
    ⟨0,⟨(neg_neg_of_pos hs).le,hs.le⟩,f_pos hp ⟨neg_neg_of_pos hs,hs⟩⟩
  intro z hz
  apply rpow_nonneg
  unfold rad
  nlinarith [sq_sqrt hp.le,mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1.le)]

/-- Identification of the exact relative error. This holds pointwise, even
on the axial line with the library's zero convention for normalization. -/
theorem relative_eq (hn : 3 < (n:ℝ)) (ht : t ∈ band n) {u : E} (hu : ‖u‖ = 1)
    (b : Basis (Fin n) ℝ E) (i : Fin n) (hi : ‖b i‖ = 1) (w : E) :
    rel ((stdGaussian E).real (hit (t/√(n:ℝ)) u)) (gaussianCompletion b i) w =
      e n t (cutoff b i w) := by
  have hd : finrank ℝ E = n := by rw [finrank_eq_card_basis b,Fintype.card_fin]
  rw [rel,gaussian_hit hn hd hu ht,gaussianCompletion_eq hn b i hi w,sphericalTail,
    sphericalTail,div_div_div_cancel_right₀ (normalizer_pos hn).ne',e]

open AngularLoss

section Geometry
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Delete the basis coordinate, keeping all other coefficients fixed. -/
def face (b : Basis (Fin n) ℝ E) (i : Fin n) (w : E) := w - b.equivFun w i • b i

theorem cutoff_face (b : Basis (Fin n) ℝ E) (i : Fin n) (hi : ‖b i‖ = 1) (w : E) :
    cutoff b i w = √(n:ℝ) * (⟪b i,face b i w⟫ / ‖face b i w‖) := by
  let z := w - ⟪b i,w⟫ • b i
  let a := ⟪b i,w⟫ - b.equivFun w i
  have hz : ⟪b i,z⟫ = 0 := by
    unfold z
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hi]
    ring
  have hy : face b i w = z + a • b i := by
    unfold face z a
    rw [sub_smul]
    abel
  have ha : ⟪b i,face b i w⟫ = a := by
    rw [hy,inner_add_right,hz,real_inner_smul_right,real_inner_self_eq_norm_sq,hi]
    ring
  have he : b.equivFun z i = -a := by
    simp [z,a]
  have ht : slopeAt b i w = a/‖z‖ := by
    change -b.equivFun (‖z‖⁻¹ • z) i = _
    rw [map_smul,Pi.smul_apply,smul_eq_mul,he]
    ring
  rw [cutoff,ht,ha]
  by_cases h : z = 0
  · have h0 : a = 0 := by simpa [h] using he.symm
    simp [h0,cut]
  have hp := norm_pos_iff.mpr h
  have hs : ‖face b i w‖ = √(‖z‖^2+a^2) := by
    rw [hy,← sqrt_sq (norm_nonneg (z+a • b i)),norm_add_sq_real,real_inner_smul_right,
      real_inner_comm,hz,norm_smul,Real.norm_eq_abs,hi,mul_one,sq_abs]
    simp
  rw [cut,hs,show 1+(a/‖z‖)^2 = (‖z‖^2+a^2)/‖z‖^2 by field_simp,
    sqrt_div (by positivity),sqrt_sq hp.le]
  field_simp

/-- The deleted angular coordinate is exactly the physical cutoff; there
is no dependence on the auxiliary deformation parameters or radial scale. -/
theorem cutoff_exitX (b : Basis (Fin n) ℝ E) (i : Fin n) (hi : ‖b i‖ = 1) (w : E)
    (d a : ℝ) {K : ℝ} (hK : 0 < K) :
    cutoff b i w = exitX (chamberDeformation b d a) d a K i (b.equivFun w) := by
  let v := deleteCoord i (b.equivFun w)
  have he : b.equivFun.symm v = face b i w := by
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply,face,map_sub,map_smul]
    unfold v deleteCoord
    congr 2
    funext j
    simp [Basis.equivFun_self,Pi.single_apply,eq_comm]
  have hq : gramQuadratic (chamberDeformation b d a) d a v = ‖face b i w‖^2 := by
    simp only [gramQuadratic,chamber_gram,he,← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [← he,Basis.equivFun_symm_apply]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  rw [cutoff_face b i hi,exitX,chamber_gram,angularW,map_smul,real_inner_smul_right,
    hq,he,sqrt_sq (norm_nonneg _),sqrt_mul (Nat.cast_nonneg _)]
  have := sqrt_pos_of_pos hK
  rw [mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,mul_assoc,
    mul_div_cancel₀ _ this.ne']

end Geometry

variable {I : Type*}

/-- Pointwise hypotheses for `SignedExit.exitMoments` with the actual
Gaussian completion and the deleted-coordinate angular input. -/
theorem exit_rows (hn : 3 < (n:ℝ)) (ht : t ∈ band n) {u : E} (hu : ‖u‖ = 1)
    (b : I → Basis (Fin n) ℝ E) (hb : ∀ c i, ‖b c i‖ = 1)
    (d a : I → ℝ) {K : I → ℝ} (hK : ∀ c, 0 < K c) :
    let x := fun c i w => exitX (chamberDeformation (b c) (d c) (a c)) (d c) (a c)
      (K c) i ((b c).equivFun w)
    let q₀ := (stdGaussian E).real (hit (t/√(n:ℝ)) u)
    let Q := fun c => gaussianCompletion (b c)
    (∀ c i, ∀ w ∈ basisInterior (b c), x c i w ∈ band n) ∧
    (∀ c i, ∀ w ∈ basisInterior (b c), discrepancy q₀ Q c i w = e n t (x c i w)) := by
  dsimp only
  constructor <;> intro c i w _ <;> rw [← cutoff_exitX (b c) i (hb c i) w _ _ (hK c)]
  · exact cutoff_mem _ _ _
  exact relative_eq hn ht hu (b c) i (hb c i) w

end SphericalCovering.SignedCutoff
