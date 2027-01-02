module

public import SignedSurvival
public import AngularConditional
public import AngularMoments
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! # Integration by parts for the diagonal Gaussian score

The law is the normalized coefficient density on the positive orthant.
The boundary at zero is killed by the corresponding coefficient; at
infinity both the primitive and its derivative are integrable on almost
every coordinate line. -/
noncomputable section
namespace SphericalCovering.SignedIBP
open AngularLoss SignedSurvival MeasureTheory Module Real Set
open scoped RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} {g h : Coeff n → ℝ}

/-- The Gaussian expectation used in the score identities. -/
def expect (B : Basis (Fin n) ℝ E) (g : Coeff n → ℝ) :=
  ∫ w, g w * AngularLoss.density (matrix B) 1 w ∂orthant (Fin n)

def score (B : Basis (Fin n) ℝ E) (i : Fin n) (w : Coeff n) := w i * matrix B w i - 1

def covariance (B : Basis (Fin n) ℝ E) (g h : Coeff n → ℝ) :=
  expect B (fun w => g w * h w) - expect B g * expect B h

def C (B : Basis (Fin n) ℝ E) (i j : Fin n) :=
  covariance B (fun w => w i / mean B 1 i) (fun w => w j / mean B 1 j)

private lemma dim (i : Fin n) : 0 < (Fintype.card (Fin n) : ℝ) := by
  rw [Fintype.card_fin]
  exact_mod_cast Nat.zero_lt_of_lt i.isLt

/-! ## A multiplicative class of integrable tests -/

/-- Sub-Gaussian growth, with arbitrary positive exponent. -/
structure Test (g : Coeff n → ℝ) : Prop where
  cont : Continuous g
  bound : ∀ c : ℝ, 0 < c → ∃ M : ℝ, 0 ≤ M ∧ ∀ w, |g w| ≤ M*exp (c * ∑ j, w j^2)

namespace Test

lemma const (a : ℝ) : Test (fun _ : Coeff n => a) := by
  refine ⟨continuous_const,fun c hc => ⟨|a|,abs_nonneg _,fun w => ?_⟩⟩
  exact le_mul_of_one_le_right (abs_nonneg _)
    (one_le_exp (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

lemma coord (i : Fin n) : Test (fun w : Coeff n => w i) := by
  refine ⟨continuous_apply i,fun c hc => ⟨1+1/c,by positivity,fun w => ?_⟩⟩
  let S := ∑ j, w j^2
  have hs : w i^2 ≤ S := Finset.single_le_sum (f := fun j => w j^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hp : 0 ≤ S := (sq_nonneg _).trans hs
  have h1 : S ≤ exp (c*S)/c := by
    rw [le_div_iff₀ hc]
    linarith only [add_one_le_exp (c*S)]
  rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
  change |w i| ≤ exp (c*S)+exp (c*S)/c
  nlinarith only [h1,hs,one_le_exp (mul_nonneg hc.le hp),sq_nonneg (|w i|-1),sq_abs (w i)]

lemma add (hg : Test g) (hh : Test h) : Test (fun w => g w+h w) := by
  refine ⟨hg.cont.fun_add hh.cont,fun c hc => ?_⟩
  obtain ⟨M,hM,h1⟩ := hg.bound c hc
  obtain ⟨N,hN,h2⟩ := hh.bound c hc
  refine ⟨M+N,by positivity,fun w => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 w) (h2 w))

lemma sub (hg : Test g) (hh : Test h) : Test (fun w => g w-h w) := by
  refine ⟨hg.cont.fun_sub hh.cont,fun c hc => ?_⟩
  obtain ⟨M,hM,h1⟩ := hg.bound c hc
  obtain ⟨N,hN,h2⟩ := hh.bound c hc
  refine ⟨M+N,by positivity,fun w => ?_⟩
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (h1 w) (h2 w))

lemma mul (hg : Test g) (hh : Test h) : Test (fun w => g w*h w) := by
  refine ⟨hg.cont.fun_mul hh.cont,fun c hc => ?_⟩
  obtain ⟨M,hM,h1⟩ := hg.bound (c/2) (by positivity)
  obtain ⟨N,hN,h2⟩ := hh.bound (c/2) (by positivity)
  refine ⟨M*N,by positivity,fun w => ?_⟩
  rw [abs_mul]
  apply (mul_le_mul (h1 w) (h2 w) (abs_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm,← exp_add,← add_mul,add_halves]

lemma matrix_coord (B : Basis (Fin n) ℝ E) (i : Fin n) : Test (fun w => matrix B w i) := by
  have he : (fun w => matrix B w i) = (fun w => ∑ j, w j * ⟪B i,B j⟫) := by
    funext w
    rw [SignedSurvival.matrix,chamber_gram,Basis.equivFun_symm_apply,inner_sum]
    simp only [real_inner_smul_right]
  rw [he]
  suffices ∀ s : Finset (Fin n), Test (fun w : Coeff n => ∑ j ∈ s, w j * ⟪B i,B j⟫) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const (n := n) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((coord j).mul (const _)).add ih

lemma score_test (B : Basis (Fin n) ℝ E) (i : Fin n) : Test (score B i) :=
  ((coord i).mul (matrix_coord B i)).sub (const _)

lemma integrable (hg : Test g) (hs : Signed (matrix B) 1) (i : Fin n) :
    Integrable (fun w => g w * AngularLoss.density (matrix B) 1 w) (orthant (Fin n)) := by
  let c := 1/(4*(Fintype.card (Fin n) : ℝ))
  have hn := dim i
  have hc : 0 < c := by unfold c; positivity
  have hG : Continuous (matrix B) := gram_continuous _ _ _
  have hm := mass_pos hs hG zero_lt_one hn
  have hd := density_law hs hG zero_lt_one hn 0
  obtain ⟨M,hM,h⟩ := hg.bound c hc
  have hi : Integrable (fun w : Coeff n => exp (-c * ∑ j, w j^2)) (orthant (Fin n)) := by
    have h' := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
      (f := fun _ : Fin n => fun x : ℝ => exp (-c * x^2)) (fun _ => integrable_exp_neg_mul_sq hc)
    simp only [Finset.mul_sum,exp_sum,orthant,volume_pi]
    exact h'.integrableOn
  apply ((hi.const_mul M).div_const (mass (matrix B) 1)).mono'
    (hg.cont.fun_mul hd.cont).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Coeff n)))] with w hw
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hd.pos w),AngularLoss.density,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hm.le
  have hw' : weight (matrix B) 1 w ≤ exp (-2*c*(∑ j, w j^2)) :=
    exp_le_exp.mpr (orthant_exponent hs zero_lt_one hn hw)
  apply (mul_le_mul (h w) hw' (exp_pos _).le (by positivity)).trans
  rw [mul_assoc,← exp_add]
  exact le_of_eq (by congr 2; ring)

end Test

/-! ## Coordinate slices of the orthant -/

private lemma insert_shift {m : ℕ} (i : Fin (m+1)) (z : Coeff m) (t : ℝ) :
    insertAt i t z = insertAt i 0 z + shift i t := by
  funext j
  by_cases h : j = i
  · subst j; simp [shift]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  simp [shift]

private lemma slice {m : ℕ} (i : Fin (m+1)) :
    MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
      ((volume.restrict (Ici (0:ℝ))).prod (orthant (Fin m))) (orthant (Fin (m+1))) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hp : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hset : e ⁻¹' (Ici (0:Coeff (m+1))) = Ici (0:ℝ) ×ˢ Ici (0:Coeff m) := by
    ext ⟨t,z⟩
    change 0 ≤ insertAt i t z ↔ 0 ≤ t ∧ 0 ≤ z
    constructor
    · intro h
      exact ⟨by simpa using h i,fun j => by simpa using h (i.succAbove j)⟩
    rintro ⟨ht,hz⟩ j
    by_cases h : j = i
    · subst j; simpa using ht
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    simpa using hz j
  unfold orthant
  rw [Measure.prod_restrict,← hset]
  exact hp.restrict_preimage measurableSet_Ici

/-- Integrate a total derivative along coordinate `i`. Fubini and the
improper FTC also cover a zero-dimensional transverse space. -/
theorem integral_partial_zero (i : Fin n) (hg : Integrable g (orthant (Fin n)))
    (hh : Integrable h (orthant (Fin n))) (hz : ∀ w, w i = 0 → g w = 0)
    (hd : ∀ w s, HasDerivAt (fun t => g (w + shift i t)) (h (w + shift i s)) s) :
    (∫ w, h w ∂orthant (Fin n)) = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have : SFinite (orthant (Fin m)) := by unfold orthant; infer_instance
    have hp := slice i
    have h1 := (hp.integrable_comp hg.aestronglyMeasurable).mpr hg
    have h2 := (hp.integrable_comp hh.aestronglyMeasurable).mpr hh
    apply ((hp.integral_comp' h).symm.trans (integral_prod_symm _ h2)).trans
    apply integral_eq_zero_of_ae
    filter_upwards [h1.prod_left_ae,h2.prod_left_ae] with z hg' hh'
    let G := fun t => g (insertAt i t z)
    let H := fun t => h (insertAt i t z)
    have hi : IntegrableOn G (Ioi (0:ℝ)) := IntegrableOn.mono_set hg' Ioi_subset_Ici_self
    have hj : IntegrableOn H (Ioi (0:ℝ)) := IntegrableOn.mono_set hh' Ioi_subset_Ici_self
    have he (s : ℝ) : HasDerivAt G (H s) s := by
      rw [show G = (fun t => g (insertAt i 0 z + shift i t)) by
        funext t; exact congrArg g (insert_shift i z t),show H s = _ from congrArg h (insert_shift i z s)]
      exact hd _ _
    have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun s _ => he s) hj hi
    change (∫ t in Ici (0:ℝ), H t) = 0
    rw [integral_Ici_eq_integral_Ioi,integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ => he s) hj hlim,
      show G 0 = 0 from hz _ (insertAt_self i 0 z),sub_zero]

variable (hs : Signed (matrix B) 1)
include hs

/-- Orthant integration by parts at temperature one. -/
theorem ibp (i : Fin n) (hg : Test g) (hh : Test h)
    (hd : ∀ w s, HasDerivAt (fun t => g (w + shift i t)) (h (w + shift i s)) s) :
    expect B (fun w => score B i w * g w) = expect B (fun w => w i * h w) := by
  let ρ := AngularLoss.density (matrix B) 1
  have h1 := ((Test.coord i).mul hg).integrable hs i
  have h2 := ((Test.coord i).mul hh).integrable hs i
  have h3 := ((Test.score_test B i).mul hg).integrable hs i
  have hi : Integrable (fun w => w i*h w*ρ w-score B i w*g w*ρ w) (orthant (Fin n)) :=
    h2.sub h3
  have he := integral_partial_zero i h1 hi (by intro w hw; simp [hw]) (by
    intro w s
    have hc : HasDerivAt (fun t => (w + shift i t) i) 1 s := by
      simpa [shift] using (hasDerivAt_id' s).const_add (w i)
    refine (((hc.fun_mul (hd w s)).fun_mul (translated_deriv B 1 i s w))).congr_deriv ?_
    simp only [gradient,translated,ρ,score,div_one]
    ring)
  rw [integral_sub h2 h3,sub_eq_zero] at he
  exact he.symm

/-! ## Score identities -/

omit hs in
lemma expect_mul (B : Basis (Fin n) ℝ E) (c : ℝ) (g : Coeff n → ℝ) :
    expect B (fun w => c*g w) = c*expect B g := by
  simp only [expect,mul_assoc,integral_const_mul]

omit hs in
lemma expect_div (B : Basis (Fin n) ℝ E) (g : Coeff n → ℝ) (c : ℝ) :
    expect B (fun w => g w/c) = expect B g/c := by
  simp only [expect,div_mul_eq_mul_div,integral_div]

lemma expect_add (i : Fin n) (hg : Test g) (hh : Test h) :
    expect B (fun w => g w+h w) = expect B g + expect B h := by
  simp only [expect,add_mul,integral_add (hg.integrable hs i) (hh.integrable hs i)]

lemma expect_sub (i : Fin n) (hg : Test g) (hh : Test h) :
    expect B (fun w => g w-h w) = expect B g - expect B h := by
  simp only [expect,sub_mul,integral_sub (hg.integrable hs i) (hh.integrable hs i)]

lemma expect_one (i : Fin n) : expect B (fun _ => 1) = 1 := by
  have h := density_law hs (gram_continuous _ _ _) zero_lt_one (dim i) 0
  simpa only [expect,one_mul] using h.prob

lemma mean_pos (i : Fin n) : 0 < mean B 1 i := by
  have hl := density_law hs (gram_continuous _ _ _) zero_lt_one (dim i) 0
  have ha : ∀ᵐ w ∂orthant (Fin n), 0 < w i * AngularLoss.density (matrix B) 1 w := by
    have hne : ∀ᵐ w : Coeff n ∂volume, w i ≠ 0 :=
      Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i 0
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Coeff n))),
      ae_restrict_of_ae hne] with w hw hi
    exact mul_pos (lt_of_le_of_ne (hw i) hi.symm) (hl.pos _)
  have hμ : orthant (Fin n) ≠ 0 := by
    intro he
    have h := hl.prob
    simp [he] at h
  have he := SignedSurvival.mean_nonneg hs zero_lt_one i
  apply lt_of_le_of_ne he
  intro h
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ha.mono fun _ hu => hu.le)
    (coordinate_integrable hs zero_lt_one i)).mp h.symm
  have : NeZero (orthant (Fin n)) := ⟨hμ⟩
  obtain ⟨w,hw,hw'⟩ := (ha.and hz).exists
  exact hw.ne' hw'

theorem score_mean (i : Fin n) : expect B (score B i) = 0 := by
  have h := ibp hs i (Test.const 1) (Test.const 0) (fun _ s => hasDerivAt_const s 1)
  simpa only [mul_one,mul_zero,expect,zero_mul,integral_zero] using h

lemma equipartition (i : Fin n) : expect B (fun w => w i*matrix B w i) = 1 := by
  have h := score_mean hs i
  unfold score at h
  rw [expect_sub hs i ((Test.coord i).mul (Test.matrix_coord B i)) (Test.const 1),
    expect_one hs i,sub_eq_zero] at h
  exact h

omit hs in
private lemma coord_deriv (i j : Fin n) (w : Coeff n) (s : ℝ) :
    HasDerivAt (fun t => (w + shift i t) j) (if i = j then 1 else 0) s := by
  by_cases h : i = j
  · subst j; simpa [shift] using (hasDerivAt_id' s).const_add (w i)
  simpa [shift,Pi.single_apply,h,Ne.symm h] using hasDerivAt_const s (w j)

omit hs in
private lemma matrix_deriv (B : Basis (Fin n) ℝ E) (i j : Fin n) (w : Coeff n) (s : ℝ) :
    HasDerivAt (fun t => matrix B (w + shift i t) j) ⟪B i,B j⟫ s := by
  have he : Pi.single i (1 : ℝ) = B.equivFun (B i) := by
    funext k
    simp only [Pi.single_apply,Basis.equivFun_self,eq_comm (a := k) (b := i)]
  simp only [SignedSurvival.matrix,chamber_gram,shift,he,map_add,map_smul,
    LinearEquiv.symm_apply_apply,inner_add_right,real_inner_smul_right,real_inner_comm (B j) (B i)]
  simpa using (((hasDerivAt_id' s).mul_const ⟪B j,B i⟫).const_add ⟪B j,B.equivFun.symm w⟫)

theorem score_coord (i j : Fin n) :
    expect B (fun w => score B i w * w j) = if i = j then mean B 1 i else 0 := by
  rw [ibp hs i (Test.coord j) (Test.const (if i = j then 1 else 0)) (coord_deriv i j)]
  split <;> simp [expect,mean]

theorem score_score (i j : Fin n) :
    expect B (fun w => score B i w * score B j w) =
      (if i = j then 1 else 0) + ⟪B i,B j⟫ * expect B (fun w => w i*w j) := by
  let δ : ℝ := if i = j then 1 else 0
  let h := fun w => δ * matrix B w j + w j * ⟪B i,B j⟫
  have hh : Test h := ((Test.const _).mul (Test.matrix_coord B j)).add
    ((Test.coord j).mul (Test.const _))
  have hd (w : Coeff n) (s : ℝ) :
      HasDerivAt (fun t => score B j (w+shift i t)) (h (w+shift i s)) s :=
    ((coord_deriv i j w s).fun_mul (matrix_deriv B i j w s)).sub_const 1
  rw [ibp hs i (Test.score_test B j) hh hd]
  have he : (fun w => w i*h w) = (fun w => δ*(w i*matrix B w j) + ⟪B i,B j⟫*(w i*w j)) := by
    funext w
    unfold h
    ring
  rw [he,expect_add hs i ((Test.const _).mul ((Test.coord i).mul (Test.matrix_coord B j)))
    ((Test.const _).mul ((Test.coord i).mul (Test.coord j))),expect_mul,expect_mul]
  congr 1
  unfold δ
  split
  · subst j; exact (one_mul _).trans (equipartition hs i)
  exact zero_mul _

/-- Formula (sig:score): the true covariance of the two normalized scores,
including the diagonal contribution. -/
theorem score_covariance (i j : Fin n) :
    covariance B (fun w => score B i w/mean B 1 i) (fun w => score B j w/mean B 1 j) =
      (if i = j then 1/mean B 1 i^2 else 0) + ⟪B i,B j⟫ * (1+C B i j) := by
  have hi := mean_pos hs i
  have hj := mean_pos hs j
  have he : expect B (fun w => w i) = mean B 1 i := rfl
  have he' : expect B (fun w => w j) = mean B 1 j := rfl
  unfold C covariance
  simp only [div_mul_div_comm,expect_div,score_mean hs,score_score hs,he,he']
  split
  · subst j
    field_simp
    ring
  field_simp
  ring

/-! ## The coefficient covariance has diagonal at most one -/

def law (B : Basis (Fin n) ℝ E) := tilted (AngularLoss.density (matrix B) 1)

lemma law_integral (i : Fin n) (g : Coeff n → ℝ) :
    (∫ w, g w ∂law B) = expect B g := by
  have h := density_law hs (gram_continuous _ _ _) zero_lt_one (dim i) 0
  rw [law,tilted,integral_withDensity_eq_integral_toReal_smul h.cont.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [expect,ENNReal.toReal_ofReal (h.pos _).le,smul_eq_mul,mul_comm]

lemma law_prob (i : Fin n) : IsProbabilityMeasure (law B) := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [integral_const,smul_eq_mul,mul_one] using (law_integral hs i (fun _ => 1)).trans
    (expect_one hs i)

private lemma tail_eq (i : Fin n) {x : ℝ} (hx : 0 ≤ x) :
    ((law B).map (fun w => w i)).real {z | x < |z|} = survival B 1 i x := by
  have hm : MeasurableSet {z : ℝ | x < |z|} := measurableSet_lt measurable_const continuous_abs.measurable
  have ha : ∀ᵐ w ∂orthant (Fin n), 0 ≤ w := ae_restrict_mem measurableSet_Ici
  have hne : ∀ᵐ w : Coeff n ∂volume, w i ≠ x :=
    Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) i x
  rw [Measure.real_def,Measure.map_apply (measurable_pi_apply i) hm,← Measure.real_def,
    ← integral_indicator_one ((measurable_pi_apply i) hm),law_integral hs i,expect,
    survival_eq B 1 i hx,← integral_indicator (measurableSet_le measurable_const (measurable_pi_apply i))]
  apply integral_congr_ae
  filter_upwards [ha,ae_restrict_of_ae hne] with w hw hwi
  have hiff : x < |w i| ↔ x ≤ w i := by
    rw [abs_of_nonneg (hw i),lt_iff_le_and_ne,and_iff_left hwi.symm]
  simp only [indicator,mem_preimage,mem_ofPred_eq,hiff,Pi.one_apply]
  split <;> simp

private lemma tail_product (i : Fin n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    survival B 1 i (x+y) ≤ survival B 1 i x * survival B 1 i y := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [unit hs zero_lt_one]
  have h := add_pos_of_pos_of_nonneg hx hy
  have h1 := positive hs zero_lt_one i hx.le
  have h2 := positive hs zero_lt_one i hy
  have h3 := positive hs zero_lt_one i h.le
  rw [← log_le_log_iff h3 (mul_pos h1 h2),log_mul h1.ne' h2.ne']
  let u := x/(x+y)
  have hu : 0 ≤ u := div_nonneg hx.le h.le
  have hv : 0 ≤ 1-u := sub_nonneg.mpr ((div_le_one h).mpr (le_add_of_nonneg_right hy))
  have he : u*(x+y) = x := div_mul_cancel₀ x h.ne'
  have hc := log_concave hs zero_lt_one i
  have hx' := hc.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) hv hu (sub_add_cancel _ _)
  have hy' := hc.2 (mem_Ici.mpr h.le) (mem_Ici.mpr le_rfl) hv hu (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,add_zero,he,unit hs zero_lt_one,log_one] at hx' hy'
  rw [show (1-u)*(x+y) = y by linarith only [he]] at hy'
  linarith only [hx',hy']

lemma coord_second (i : Fin n) :
    expect B (fun w => w i ^ 2) ≤ 2*mean B 1 i^2 := by
  have := law_prob hs i
  let ν := (law B).map (fun w => w i)
  have : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl,Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]
    simp
  have ht (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ν.real {z | x+y < |z|} ≤
      ν.real {z | x < |z|} * ν.real {z | y < |z|} := by
    unfold ν
    rw [tail_eq hs i (add_nonneg hx hy),tail_eq hs i hx,tail_eq hs i hy]
    exact tail_product hs i hx hy
  have h := (moments_of_tail ν ht 2 (by decide)).2
  norm_num [sq_abs,Nat.factorial] at h
  unfold ν at h
  rw [integral_map (measurable_pi_apply i).aemeasurable
      (show Continuous (fun z : ℝ => z^2) by fun_prop).aestronglyMeasurable,
    integral_map (measurable_pi_apply i).aemeasurable
      (show Continuous (fun z : ℝ => |z|) by fun_prop).aestronglyMeasurable,
    law_integral hs i,law_integral hs i] at h
  have he : expect B (fun w => |w i|) = mean B 1 i := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0 : Coeff n)))] with w hw
    simp only [abs_of_nonneg (show 0 ≤ w i from hw i)]
  rwa [he] at h

theorem C_diagonal (i : Fin n) : C B i i ≤ 1 := by
  have hi := mean_pos hs i
  have he : expect B (fun w => w i) = mean B 1 i := rfl
  unfold C covariance
  simp only [← sq,div_pow,expect_div,he]
  field_simp
  linarith only [coord_second hs i]

end SphericalCovering.SignedIBP
