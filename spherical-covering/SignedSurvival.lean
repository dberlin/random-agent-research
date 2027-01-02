module

public import SignedTangent
public import AngularEntropy
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-! # Gaussian chamber survival

The coefficient event `w i ≥ t` is a translation of the orthant. This
keeps the integrand strictly positive for Prékopa–Leindler and allows
one to differentiate the density instead of the moving boundary. -/

noncomputable section
namespace SphericalCovering.SignedSurvival
open AngularLoss MeasureTheory Module Filter Set
open scoped RealInnerProductSpace Topology ENNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Basis (Fin n) ℝ E} {K : ℝ} {i : Fin n}

abbrev Coeff (n : ℕ) := Fin n → ℝ

def matrix (B : Basis (Fin n) ℝ E) := gram (chamberDeformation B 0 0) 0 0

theorem matrix_eq (B : Basis (Fin n) ℝ E) (d a : ℝ) :
    matrix B = gram (chamberDeformation B d a) d a := by
  funext w i
  rw [matrix,chamber_gram,chamber_gram]

def shift (i : Fin n) (t : ℝ) : Coeff n := t • Pi.single i (1 : ℝ)

def translated (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) (t : ℝ) (w : Coeff n) :=
  AngularLoss.density (matrix B) K (w + shift i t)

def survival (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) (t : ℝ) :=
  ∫ w, translated B K i t w ∂orthant (Fin n)

def mean (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) :=
  ∫ w, w i * AngularLoss.density (matrix B) K w ∂orthant (Fin n)

private lemma shift_image (B : Basis (Fin n) ℝ E) (i : Fin n) (t : ℝ) :
    B.equivFun.symm (shift i t) = t • B i := by
  have he : Pi.single i (1 : ℝ) = B.equivFun (B i) := by
    funext j
    simp only [Pi.single_apply,Basis.equivFun_self,eq_comm (a := j) (b := i)]
  rw [shift,he,map_smul,LinearEquiv.symm_apply_apply]

private lemma dim (i : Fin n) : 0 < (Fintype.card (Fin n) : ℝ) := by
  rw [Fintype.card_fin]
  exact_mod_cast Nat.zero_lt_of_lt i.isLt

private lemma matrix_cont (B : Basis (Fin n) ℝ E) : Continuous (matrix B) :=
  gram_continuous _ _ _

private lemma pairing (B : Basis (Fin n) ℝ E) (w : Coeff n) :
    (∑ j, w j * matrix B w j) = ‖B.equivFun.symm w‖^2 := by
  simp only [matrix,chamber_gram,← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [Basis.equivFun_symm_apply B w]
  rw [sum_inner]
  simp only [real_inner_smul_left]

private lemma shift_preserving (i : Fin n) (t : ℝ) :
    MeasurePreserving (fun w => w + shift i t) (orthant (Fin n))
      (volume.restrict (Ici (shift i t))) := by
  have he : (fun w => w + shift i t) ⁻¹' Ici (shift i t) = Ici 0 := by
    ext w
    simp
  have h := (measurePreserving_add_right volume (shift i t)).restrict_preimage
    (measurableSet_Ici (a := shift i t))
  rw [he] at h
  exact h

private lemma shift_set (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    Ici (shift i t) = {w : Coeff n | t ≤ w i} ∩ Ici 0 := by
  ext w
  change shift i t ≤ w ↔ t ≤ w i ∧ 0 ≤ w
  constructor
  · intro h
    refine ⟨by simpa [shift] using h i,fun j => le_trans ?_ (h j)⟩
    simp only [shift,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    split <;> simp [ht]
  rintro ⟨hi,hw⟩ j
  by_cases hj : j = i
  · subst j; simpa [shift] using hi
  simpa [shift,Pi.single_apply,hj] using hw j

lemma survival_eq (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    survival B K i t = ∫ w in {w : Coeff n | t ≤ w i}, AngularLoss.density (matrix B) K w ∂orthant (Fin n) := by
  have h := (shift_preserving i t).integral_comp (MeasurableEquiv.addRight (shift i t)).measurableEmbedding
    (AngularLoss.density (matrix B) K)
  rw [shift_set i ht,← Measure.restrict_restrict (measurableSet_le measurable_const (measurable_pi_apply i))] at h
  exact h

variable (hm : Signed (matrix B) K) (hk : 0 < K)
include hm hk

private lemma law (i : Fin n) (D : Operator (Fin n)) :
    Law (AngularLoss.density (matrix B) K) D (energy (matrix B) K D) :=
  density_law hm (matrix_cont B) hk (dim i) D

lemma unit (i : Fin n) : survival B K i 0 = 1 := by
  simpa [survival,translated,shift] using (law hm hk i 0).prob

lemma translated_integrable (i : Fin n) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (translated B K i t) (orthant (Fin n)) := by
  have h := law hm hk i 0
  apply ((shift_preserving i t).integrable_comp h.cont.aestronglyMeasurable).mpr
  rw [shift_set i ht]
  exact IntegrableOn.mono_set h.finite inter_subset_right

lemma positive (i : Fin n) {t : ℝ} (ht : 0 ≤ t) : 0 < survival B K i t := by
  have h := law hm hk i 0
  rw [survival,integral_pos_iff_support_of_nonneg (f := translated B K i t)
    (fun w => (h.pos (w + shift i t)).le)
    (translated_integrable hm hk i ht)]
  have hs : Function.support (translated B K i t) = univ :=
    eq_univ_of_forall fun w => (h.pos (w + shift i t)).ne'
  rw [hs]
  by_contra! hzero
  have he := Measure.measure_univ_eq_zero.mp (nonpos_iff_eq_zero.mp hzero)
  have h1 := h.prob
  simp [he] at h1

lemma coordinate_integrable (i : Fin n) :
    Integrable (fun w => w i * AngularLoss.density (matrix B) K w) (orthant (Fin n)) := by
  have h := law hm hk i LinearMap.id
  apply (h.finite.add h.second).mono' ((continuous_apply i).fun_mul h.cont).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Coeff n)))] with w hw
  have hi : 0 ≤ w i := hw i
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hi (h.pos _).le)]
  have hs : w i ^ 2 ≤ deformationSq LinearMap.id w :=
    Finset.single_le_sum (f := fun j => w j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change _ ≤ AngularLoss.density (matrix B) K w + deformationSq LinearMap.id w * AngularLoss.density (matrix B) K w
  linarith only [mul_le_mul_of_nonneg_right (show w i ≤ 1 + deformationSq LinearMap.id w by
    nlinarith [sq_nonneg (w i-1)]) (h.pos w).le]

lemma mean_nonneg (i : Fin n) : 0 ≤ mean B K i := by
  have h := law hm hk i 0
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Coeff n)))] with w hw
  exact mul_nonneg (hw i) (h.pos _).le

/-- Fubini on the set `0 < t ≤ w i`. This also proves integrability of the survival. -/
theorem layer_cake (i : Fin n) : IntegrableOn (survival B K i) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), survival B K i t) = mean B K i := by
  let ρ := AngularLoss.density (matrix B) K
  let μ := orthant (Fin n)
  have : SFinite μ := by unfold μ orthant; infer_instance
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let F (w : Coeff n) (t : ℝ) := if t ≤ w i then ρ w else 0
  have h := law hm hk i 0
  have hmeas : Measurable (Function.uncurry F) := by
    change Measurable (fun p : Coeff n × ℝ => if p.2 ≤ p.1 i then ρ p.1 else 0)
    exact Measurable.ite (measurableSet_le measurable_snd ((measurable_pi_apply i).comp measurable_fst))
      (h.cont.measurable.comp measurable_fst) measurable_const
  have hw : ∀ᵐ w ∂μ, 0 ≤ w := ae_restrict_mem measurableSet_Ici
  have he (w : Coeff n) : F w = (Iic (w i)).indicator (fun _ => ρ w) := by
    funext t; simp [F,indicator]
  have ht (w : Coeff n) (hw' : 0 ≤ w) : (∫ t, F w t ∂ν) = w i * ρ w := by
    rw [he,integral_indicator measurableSet_Iic,setIntegral_const]
    simp [ν,Measure.real,Measure.restrict_apply measurableSet_Iic,Iic_inter_Ioi,
      Real.volume_Ioc,ENNReal.toReal_ofReal (show 0 ≤ w i from hw' i)]
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with w
      change Integrable (F w) ν
      rw [he]
      apply IntegrableOn.integrable_indicator _ measurableSet_Iic
      refine integrableOn_const ?_
      simp [ν,Measure.restrict_apply measurableSet_Iic,Iic_inter_Ioi,Real.volume_Ioc]
    apply (coordinate_integrable hm hk i).congr
    filter_upwards [hw] with w hw'
    change w i * ρ w = ∫ t, ‖F w t‖ ∂ν
    rw [← ht w hw']
    apply integral_congr_ae
    filter_upwards with t
    exact (Real.norm_of_nonneg (show 0 ≤ F w t by unfold F; split; exact (h.pos _).le; exact le_rfl)).symm
  have hs : (fun t => ∫ w, F w t ∂μ) =ᵐ[ν] survival B K i := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht'
    rw [survival_eq B K i (le_of_lt ht'),← integral_indicator
      (measurableSet_le measurable_const (measurable_pi_apply i))]
    rfl
  refine ⟨hi.integral_prod_right.congr hs,?_⟩
  rw [integral_congr_ae hs.symm,← integral_integral_swap hi]
  exact integral_congr_ae (hw.mono ht)

private lemma translated_cont (i : Fin n) (t : ℝ) : Continuous (translated B K i t) :=
  (law hm hk i 0).cont.comp (continuous_id'.add continuous_const)

private lemma translated_log (i : Fin n) (t : ℝ) (w : Coeff n) :
    Real.log (translated B K i t w) =
      -‖B.equivFun.symm w + t • B i‖^2 / (2*K) - Real.log (mass (matrix B) K) := by
  unfold translated AngularLoss.density weight
  rw [Real.log_div (Real.exp_pos _).ne' (mass_pos hm (matrix_cont B) hk (dim i)).ne',
    Real.log_exp,pairing,map_add,shift_image]

omit hm hk in
private lemma mix_sq (x y : E) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    ‖(1-a) • x + a • y‖^2 ≤ (1-a)*‖x‖^2 + a*‖y‖^2 := by
  have h := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ha'.le)) (sq_nonneg ‖x-y‖)
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [h]

private lemma translated_mix (i : Fin n) {a : ℝ} (ha : 0 < a) (ha' : a < 1)
    (t u : ℝ) (x y : Coeff n) :
    translated B K i t x ^ (1-a) * translated B K i u y ^ a ≤
      translated B K i ((1-a)*t + a*u) ((1-a) • x + a • y) := by
  have hp (v : ℝ) (w : Coeff n) : 0 < translated B K i v w := (law hm hk i 0).pos _
  rw [Real.rpow_def_of_pos (hp _ _),Real.rpow_def_of_pos (hp _ _),← Real.exp_add,
    ← Real.le_log_iff_exp_le (hp _ _),translated_log hm hk,translated_log hm hk,
    translated_log hm hk,map_add,map_smul,map_smul,add_smul,← smul_smul,← smul_smul,
    add_add_add_comm,← smul_add,← smul_add]
  field_simp
  linarith only [mix_sq (B.equivFun.symm x + t • B i) (B.equivFun.symm y + u • B i) ha ha']

theorem log_concave (i : Fin n) :
    ConcaveOn ℝ (Ici 0) (fun z => Real.log (survival B K i z)) := by
  refine ⟨convex_Ici _,?_⟩
  intro t ht u hu a b ha hb hab
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with ha|ha
  · subst a; simp at hab; simp [hab]
  rcases hb.eq_or_lt with hb|hb
  · subst b; simp at hab; simp [hab]
  have hb' : b < 1 := by linarith
  have he : a = 1-b := by linarith
  subst a
  have ht' : 0 ≤ t := ht
  have hu' : 0 ≤ u := hu
  have hv := add_nonneg (mul_nonneg ha.le ht') (mul_nonneg hb.le hu')
  have hp (v : ℝ) (w : Coeff n) : 0 < translated B K i v w := (law hm hk i 0).pos _
  have h := orthant_prekopa_leindler (Fin n) (translated B K i t) (translated B K i u)
    (translated B K i ((1-b)*t+b*u)) b hb hb'
    (translated_cont hm hk _ _) (translated_cont hm hk _ _) (translated_cont hm hk _ _)
    (hp _) (hp _) (hp _) (translated_integrable hm hk i ht') (translated_integrable hm hk i hu')
    (translated_integrable hm hk i hv) (fun x y _ _ => translated_mix hm hk i hb hb' t u x y)
  rw [Real.le_log_iff_exp_le (positive hm hk i hv),Real.exp_add,mul_comm (1-b),mul_comm b,
    ← Real.rpow_def_of_pos (positive hm hk i ht'),← Real.rpow_def_of_pos (positive hm hk i hu')]
  exact h

def gradient (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) (t : ℝ) (w : Coeff n) :=
  -(matrix B (w + shift i t) i * translated B K i t w)/K

omit hm hk in
lemma translated_deriv (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) (t : ℝ) (w : Coeff n) :
    HasDerivAt (fun u => translated B K i u w) (gradient B K i t w) t := by
  have hd : HasDerivAt (fun u : ℝ => B.equivFun.symm w + u • B i) (B i) t := by
    simpa using ((hasDerivAt_id' t).smul_const (B i)).const_add (B.equivFun.symm w)
  unfold gradient translated AngularLoss.density weight
  simp only [pairing]
  rw [matrix,chamber_gram]
  simp only [map_add,shift_image]
  refine ((((hd.norm_sq.neg).div_const (2*K)).exp).div_const _).congr_deriv ?_
  simp only [Pi.neg_apply]
  rw [real_inner_comm]
  ring

omit hm hk in
private lemma absorb {k : ℝ} (hk : 0 < k) (v : ℝ) :
    v * Real.exp (-v^2/(2*k)) ≤ (1+4*k)*Real.exp (-v^2/(4*k)) := by
  have he := Real.add_one_le_exp (v^2/(4*k))
  have hb : v ≤ (1+4*k)*Real.exp (v^2/(4*k)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
    field_simp
    nlinarith [mul_nonneg hk.le (sq_nonneg (v-1/2)),sq_nonneg k,sq_nonneg v]
  apply (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
  rw [mul_assoc,← Real.exp_add,show v^2/(4*k) + -v^2/(2*k) = -v^2/(4*k) by ring]

omit hm hk in
private lemma shift_sq (x y : E) {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    ‖x‖^2 ≤ 2*‖x+t • y‖^2 + 2*‖y‖^2 := by
  have h : ‖x‖ ≤ ‖x+t • y‖ + ‖y‖ := by
    have h1 := norm_sub_le (x+t • y) (t • y)
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs] at h1
    exact h1.trans (add_le_add_right
      (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨ht.1.le,ht.2.le⟩)) _)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖x+t • y‖-‖y‖)]
private def envelope (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) (w : Coeff n) :=
  (‖B i‖*(1+4*K)*Real.exp (‖B i‖^2/(4*K))/mass (matrix B) K/K) *
    Real.exp (-(1/(8*(Fintype.card (Fin n) : ℝ))) * ∑ j, w j^2)

omit hm hk in
private lemma envelope_integrable (B : Basis (Fin n) ℝ E) (K : ℝ) (i : Fin n) :
    Integrable (envelope B K i) (orthant (Fin n)) := by
  have hn := dim i
  let c := 1/(8*(Fintype.card (Fin n) : ℝ))
  have hc : 0 < c := by unfold c; positivity
  have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun _ : Fin n => fun x : ℝ => Real.exp (-c*x^2))
    (fun _ => integrable_exp_neg_mul_sq hc)
  unfold envelope
  apply Integrable.const_mul
  simp only [Finset.mul_sum,Real.exp_sum,orthant,volume_pi]
  exact h.integrableOn

private lemma gradient_bound (i : Fin n) (w : Coeff n) (hw : 0 ≤ w)
    (t : ℝ) (ht : t ∈ Ioo (-1) 1) :
    ‖gradient B K i t w‖ ≤ envelope B K i w := by
  let v := B.equivFun.symm w + t • B i
  let c := 1/(8*(Fintype.card (Fin n) : ℝ))
  have hn := dim i
  have hm' := mass_pos hm (matrix_cont B) hk hn
  have hb : -‖v‖^2/(4*K) ≤ ‖B i‖^2/(4*K) + -c * ∑ j, w j^2 := by
    have he := orthant_exponent hm hk hn hw
    rw [pairing] at he
    have hs := shift_sq (B.equivFun.symm w) (B i) ht
    unfold c v
    field_simp at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hs hn.le]
  have hv : ‖v‖*Real.exp (-‖v‖^2/(2*K)) ≤
      (1+4*K)*(Real.exp (‖B i‖^2/(4*K))*Real.exp (-c*∑ j, w j^2)) := by
    rw [← Real.exp_add]
    exact (absorb hk _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by positivity))
  unfold gradient envelope
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_of_pos hk,
    abs_of_pos (show 0 < translated B K i t w from (law hm hk i 0).pos _)]
  unfold translated AngularLoss.density weight
  rw [pairing,show matrix B (w+shift i t) i = _ from chamber_gram B 0 0 _ i,map_add,shift_image]
  change |⟪B i,v⟫| * (Real.exp (-‖v‖^2/(2*K))/mass (matrix B) K) / K ≤ _
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_real_inner_le_norm (B i) v) (div_nonneg (Real.exp_pos _).le hm'.le)) hk.le)
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hk.le
  apply div_le_div_of_nonneg_right _ hm'.le
  rw [mul_assoc (‖B i‖) ‖v‖,mul_assoc (‖B i‖*(1+4*K)),mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg (B i))

omit hm hk in
private lemma matrix_apply (B : Basis (Fin n) ℝ E) (i : Fin n) (w : Coeff n) :
    matrix B w i = ∑ j, w j * ⟪B i,B j⟫ := by
  rw [matrix,chamber_gram,Basis.equivFun_symm_apply,inner_sum]
  simp only [real_inner_smul_right]

lemma gradient_mean (i : Fin n) :
    (∫ w, gradient B K i 0 w ∂orthant (Fin n)) = -(matrix B (mean B K) i)/K := by
  simp only [gradient,translated,shift,zero_smul,add_zero,integral_div,integral_neg,
    matrix_apply,Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [mul_right_comm (_ : ℝ) (⟪B i,_⟫ : ℝ) (AngularLoss.density (matrix B) K _),
      integral_mul_const,mean]
  intro j _
  simp only [mul_right_comm (_ : ℝ) (⟪B i,_⟫ : ℝ) (AngularLoss.density (matrix B) K _)]
  exact (coordinate_integrable hm hk j).mul_const _

theorem derivative (i : Fin n) :
    HasDerivAt (survival B K i) (-(matrix B (mean B K) i)/K) 0 := by
  rw [← gradient_mean hm hk i]
  have hc : Continuous (gradient B K i 0) := by
    have h1 := translated_cont hm hk i 0
    have h2 := matrix_cont B
    unfold gradient
    fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := translated B K i) (F' := gradient B K i)
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (translated_cont hm hk i t).aestronglyMeasurable)
    (translated_integrable hm hk i le_rfl) hc.aestronglyMeasurable ?_
    (envelope_integrable B K i)
    (Eventually.of_forall fun w t _ => translated_deriv B K i t w)).2
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Coeff n)))] with w hw
  exact gradient_bound hm hk i w hw

/-- Product bound under the normalized orthant law. The case of a nonpositive
axial mean is immediate and requires no division by the initial hazard. -/
theorem product (i : Fin n) : mean B K i * matrix B (mean B K) i ≤ K := by
  rcases le_or_gt (matrix B (mean B K) i) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (mean_nonneg hm hk i) h).trans hk.le
  obtain ⟨hi,he⟩ := layer_cake hm hk i
  have hd := (derivative hm hk i).hasDerivWithinAt (s := Ici 0)
  rw [neg_div] at hd
  have h1 := SignedTangent.survival_product (div_pos h hk) (unit hm hk i) hd
    (log_concave hm hk i) hi
  rw [he,div_mul_eq_mul_div,div_le_iff₀ hk,one_mul,mul_comm] at h1
  exact h1

/-- The `Centroid.survival` field, with the radial first-moment relation
kept separate from the orthant calculation. -/
theorem centroid_survival {σ : ℝ} {b : Coeff n} (hb : mean B K = σ • b)
    (d a : ℝ) (i : Fin n) :
    σ^2 * b i * gram (chamberDeformation B d a) d a b i ≤ K := by
  have h := product hm hk i
  rw [hb,matrix_eq B d a,chamber_gram,map_smul,real_inner_smul_right,Pi.smul_apply,
    smul_eq_mul] at h
  rw [chamber_gram]
  linarith only [h]

omit hm hk in
/-- For the standard Gaussian the signed condition is needed only at `1`.
The caller supplies the mean radial factor and the angular coefficient means. -/
theorem chamber_product (hs : Signed (matrix B) 1) {r : ℝ} {l : Coeff n}
    (hl : mean B 1 = r • l) (hn : 1 < (n : ℝ)) (hr : (n-1 : ℝ)/n ≤ r^2) (i : Fin n) :
    matrix B l i * l i ≤ (n : ℝ)/(n-1) := by
  have h := centroid_survival hs zero_lt_one hl 0 0 i
  rw [← matrix_eq B 0 0] at h
  have hn' : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ)-1 := by linarith
  rcases le_or_gt (matrix B l i*l i) 0 with hneg|hpos
  · exact hneg.trans (div_pos hn' hn1).le
  have h1 := mul_le_mul_of_nonneg_right hr hpos.le
  rw [div_mul_eq_mul_div] at h1
  have h2 : ((n:ℝ)-1)*(matrix B l i*l i)/n ≤ 1 := by linarith only [h,h1]
  rw [div_le_iff₀ hn'] at h2
  rw [le_div_iff₀ hn1]
  linarith only [h2]

end SphericalCovering.SignedSurvival
