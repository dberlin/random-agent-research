module

public import SignedRegularCone
public import ChartHermite
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedRegularMoments
open SignedRegularCone MeasureTheory Real Finset AngularLoss
open ChartGaussian.Dirichlet
open scoped Classical Polynomial

variable {p : ℕ} {K : ℝ}
local notation "N" => (p+1:ℕ)
local notation "D" => regularD N K
local notation "A" => regularA N K
local notation "E" => SignedRegularCone.expect p K
local notation "I" => Set.Icc (1:ℝ) (p:ℝ)
local notation "W" => SphericalCovering.density (form p K)

/-- The angular tilt of the uniform simplex law, after the radial integral. -/
def weight (p : ℕ) (K v : ℝ) :=
  (regularA (p+1:ℕ) K + regularD (p+1:ℕ) K * v / p)^(-(p:ℝ)/2)

def centre (p : ℕ) (K : ℝ) := SignedRegularCone.expect p K id

def sq (u v : ℝ) := (v-u)^2

def variance (p : ℕ) (K : ℝ) := SignedRegularCone.expect p K (sq (centre p K))

variable (h : Range p K)
include h

private lemma hp : 0 < p := by exact_mod_cast h.hp
private lemma hp₁ : 1 ≤ (p:ℝ) := by have := h.dim; push_cast at this; linarith

private lemma restrict_data {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Measurable (fun b : Fin p → ℝ => f (min (p:ℝ) (max 1 (V b)))) ∧
    ∃ M, ∀ b ∈ positiveCone p, |f (V b)| ≤ M := by
  have hm : Measurable (fun b : Fin p → ℝ => min (p:ℝ) (max 1 (V b))) := by
    unfold V
    fun_prop
  have hx (b : Fin p → ℝ) : min (p:ℝ) (max 1 (V b)) ∈ I :=
    ⟨le_min (hp₁ h) (le_max_left _ _),min_le_left _ _⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hf.abs
  exact ⟨hf.domRestrict.measurable.comp (hm.subtype_mk (h := hx)),M,
    fun b hb => hM ⟨V b,V_bounds b hb (hp h),rfl⟩⟩

private lemma int {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    IntegrableOn (fun b => f (V b) * W b) (positiveCone p) := by
  obtain ⟨hm,M,hM⟩ := restrict_data h hf
  have hc : AEStronglyMeasurable (fun b => f (V b)) (volume.restrict (positiveCone p)) := by
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (μ := volume) open_positiveCone.measurableSet] with b hb
    obtain ⟨hl,hu⟩ := V_bounds b hb (hp h)
    rw [max_eq_right hl,min_eq_right hu]
  refine (h.integrable.norm.const_mul M).integrableOn.mono'
    (hc.mul h.integrable.integrableOn.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) open_positiveCone.measurableSet] with b hb
  rw [norm_mul,Real.norm_eq_abs (f _)]
  exact mul_le_mul_of_nonneg_right (hM b hb) (norm_nonneg _)

lemma mono {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (le : ∀ v ∈ I, f v ≤ g v) : E f ≤ E g := by
  apply div_le_div_of_nonneg_right _ h.mass_pos.le
  refine setIntegral_mono_on (int h hf) (int h hg) open_positiveCone.measurableSet ?_
  intro b hb
  exact mul_le_mul_of_nonneg_right (le _ (V_bounds b hb (hp h))) (exp_pos _).le

lemma const (c : ℝ) : E (fun _ => c) = c := by
  rw [SignedRegularCone.expect,integral_const_mul]
  exact mul_div_cancel_right₀ _ h.mass_pos.ne'

omit h in
lemma mul (c : ℝ) (f : ℝ → ℝ) : E (fun v => c * f v) = c * E f := by
  simp only [SignedRegularCone.expect,mul_assoc,integral_const_mul,mul_div_assoc]

lemma add {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    E (fun v => f v + g v) = E f + E g := by
  simp only [SignedRegularCone.expect,add_mul,integral_add (int h hf) (int h hg),add_div]

lemma sub {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    E (fun v => f v - g v) = E f - E g := by
  simp only [SignedRegularCone.expect,sub_mul,integral_sub (int h hf) (int h hg),sub_div]

def simpleWeight (p : ℕ) (f : ℝ → ℝ) (z : Dir p) :=
  if z.val ∈ positiveCone p then (total z.val ^ p)⁻¹ * f (V z.val) else 0

def J (p : ℕ) (f : ℝ → ℝ) :=
  ((p-1).factorial : ℝ) * ∫ z, simpleWeight p f z ∂(volume : Measure (Vec p)).toSphere

lemma simplex_V {b : Fin p → ℝ} (hb : b ∈ positiveCone p) :
    spread (simplex b) + 1 = V b := by
  rw [← V_scale b (inv_pos.mpr (total_pos (hp h) hb))]
  change spread (simplex b) + 1 = (p:ℝ)*(∑ i, simplex b i ^ 2)/total (simplex b)^2
  rw [simplex_total (hp h) hb,one_pow,div_one,spread,sub_add_cancel]

private lemma J_eq (f : ℝ → ℝ) : J p f = uniform (fun b : Vec p => f (spread b + 1)) := by
  unfold J uniform angular
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z.val ∈ positiveCone p
  · simp only [simpleWeight,ite_eq_left hz,simplex_V h hz]
  simp only [simpleWeight,ite_eq_right hz]

private lemma J_integrable {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Integrable (simpleWeight p f) (volume : Measure (Vec p)).toSphere := by
  let c := fun _ : ℝ => (1:ℝ)
  have hi : Integrable (simpleWeight p c) (volume : Measure (Vec p)).toSphere := by
    by_contra hbad
    have hz : J p c = 0 := by rw [J,integral_undef hbad,mul_zero]
    rw [J_eq h,show uniform (fun b : Vec p => c (spread b + 1)) = 1 from uniform_one (hp h)] at hz
    exact one_ne_zero hz
  obtain ⟨hm,M,hM⟩ := restrict_data h hf
  have he (z : Dir p) : simpleWeight p f z =
      simpleWeight p c z * f (min (p:ℝ) (max 1 (V z.val))) := by
    unfold simpleWeight c
    split
    · next hz =>
      obtain ⟨hl,hu⟩ := V_bounds _ hz (hp h)
      rw [max_eq_right hl,min_eq_right hu,mul_one]
    rw [zero_mul]
  have hm' : AEStronglyMeasurable (simpleWeight p f) (volume : Measure (Vec p)).toSphere := by
    rw [funext he]
    exact hi.aestronglyMeasurable.mul (hm.comp measurable_subtype_coe).aestronglyMeasurable
  apply (hi.norm.mul_const M).mono' hm'
  filter_upwards with z
  unfold simpleWeight c
  split
  · next hz =>
    rw [norm_mul,mul_one,Real.norm_eq_abs (f _)]
    exact mul_le_mul_of_nonneg_left (hM z.val hz) (norm_nonneg _)
  simp

lemma J_mono {f g : ℝ → ℝ} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (le : ∀ x ∈ I, f x ≤ g x) : J p f ≤ J p g := by
  unfold J
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono (J_integrable h hf) (J_integrable h hg) (fun z => ?_)
  unfold simpleWeight
  split
  · next hz =>
    have := total_pos (hp h) hz
    exact mul_le_mul_of_nonneg_left (le _ (V_bounds _ hz (hp h))) (by positivity)
  exact le_rfl

private lemma arg_pos {v : ℝ} (hv : 0 ≤ v) : 0 < A+D*v/p :=
  add_pos_of_pos_of_nonneg h.ha (div_nonneg (mul_nonneg h.hd.le hv) h.hp.le)

lemma weight_cont : ContinuousOn (weight p K) I := by
  unfold weight
  apply ContinuousOn.rpow_const (by fun_prop)
  exact fun _ hx => Or.inl (arg_pos h (zero_le_one.trans hx.1)).ne'

lemma weight_anti : AntitoneOn (weight p K) I := by
  intro x hx y _ hxy
  exact rpow_le_rpow_of_nonpos (arg_pos h (zero_le_one.trans hx.1))
    (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy h.hd.le) h.hp.le) _)
    (by linarith [h.hp])

lemma tilt_law {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    ((p-1).factorial : ℝ) * (mass p K * E f) =
      radialConstant p * J p (fun v => weight p K v * f v) := by
  rw [SignedRegularCone.expect,mul_div_cancel₀ _ h.mass_pos.ne',disintegrate (hp h) (int h hf),J,
    mul_left_comm (radialConstant p),← integral_const_mul]
  congr 1
  unfold angular
  apply integral_congr_ae
  filter_upwards with z
  unfold simpleWeight
  split
  · next hz =>
    have hp' := total_pos (hp h) hz
    have hq : form p K (simplex z.val) = A + D*V z.val/p := by
      rw [form_eq]
      have hv := simplex_V h hz
      unfold spread at hv
      rw [sub_add_cancel] at hv
      rw [← hv,show (∑ i, simplex z.val i) = 1 from simplex_total (hp h) hz]
      have := h.hp
      field_simp
      ring
    have h₀ : 1 < p := by have := h.dim; push_cast at this; exact_mod_cast (by linarith : 1 < (p:ℝ))
    have hs (r : ℝ) (hr : 0 < r) :
        r^(p-1) * (f (V (r • simplex z.val)) * W (r • simplex z.val)) =
        f (V z.val) * (r^(p-1) * exp (-(r^2*(A+D*V z.val/p))/2)) := by
      rw [V_scale _ hr,show V (simplex z.val) = V z.val from V_scale _ (inv_pos.mpr hp'),
        SphericalCovering.density,show form p K (r • simplex z.val) = r^2 * form p K (simplex z.val)
          from gramQuadratic_smul _ _ _ _ _,hq]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hs,integral_const_mul,
      radialGaussian_integral h₀ (arg_pos h (V_nonneg z.val))]
    dsimp only [weight]
    ring
  rw [mul_zero]

private lemma transfer_sign {f : ℝ → ℝ} (hf : ContinuousOn f I)
    (hu : J p (fun v => weight p K v * f v) ≤ 0) : E f ≤ 0 := by
  have ht := mul_nonpos_of_nonneg_of_nonpos (radialConstant_pos p).le hu
  rw [← tilt_law h hf] at ht
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right ht (by positivity)) h.mass_pos

/-- Finite scalar evaluation of a polynomial in V under the uniform simplex
law. There is no numerical cubature or unevaluated integral in this sum. -/
def score (p : ℕ) (P : Polynomial ℝ) :=
  ∑ j ∈ P.support, P.coeff j * ((p:ℝ)^j * (momentA (0 : Fin p → ℕ) j : ℝ) /
      (p.ascFactorial (2*j) : ℝ))

lemma score_eq (P : Polynomial ℝ) : J p P.eval = score p P := by
  rw [J_eq h]
  have h₁ := uniform_expansion (hp h) (0 : Fin p → ℕ) P.coeff P.support
  have he (x : ℝ) : (∑ j ∈ P.support, P.coeff j * x^j) = P.eval x :=
    Polynomial.eval_eq_sum.symm
  simpa only [score,he,monomial,Pi.zero_apply,pow_zero,prod_const_one,one_mul,sum_const_zero,
    zero_add] using h₁

/-- A tilted moment certificate consists only of a pointwise polynomial
majorant on [1,p] and a finite sum of rational Dirichlet moments. -/
structure Certificate (p : ℕ) (K : ℝ) (f : ℝ → ℝ) (B : ℝ) where
  poly : Polynomial ℝ
  major : ∀ v ∈ Set.Icc (1:ℝ) p, weight p K v * (f v - B) ≤ poly.eval v
  check : score p poly ≤ 0

lemma certificate {f : ℝ → ℝ} {B : ℝ} (hf : ContinuousOn f I)
    (hc : Certificate p K f B) : E f ≤ B := by
  have hp' : Continuous hc.poly.eval := continuous_iff_continuousAt.mpr fun x =>
    (hc.poly.hasDerivAt x).continuousAt
  have hsub := hf.sub (continuousOn_const (c := B))
  have hle := J_mono h ((weight_cont h).mul hsub) hp'.continuousOn hc.major
  rw [score_eq h] at hle
  have := transfer_sign h (f := fun v => f v-B) hsub (hle.trans hc.check)
  rw [sub h hf continuousOn_const,const h] at this
  exact sub_nonpos.mp this

private lemma J_affine (c B : ℝ) :
    J p (fun v => c*(v-B)) = c * (1 + ((p:ℝ)-1)/(p+1) - B) := by
  let u := fun x : ℝ => x-1
  let g := fun _ : ℝ => (1:ℝ)
  have hu : J p u = ((p:ℝ)-1)/(p+1) := by
    rw [J_eq h]
    simp only [u,add_sub_cancel_right]
    exact uniform_spread (hp h)
  have hg : J p g = 1 := by rw [J_eq h]; exact uniform_one (hp h)
  have he : simpleWeight p (fun v => c*(v-B)) =
      fun z => c*(simpleWeight p u z + (1-B)*simpleWeight p g z) := by
    funext z
    simp only [simpleWeight,u,g]
    split <;> ring
  have hi := J_integrable h (show ContinuousOn u I by unfold u; fun_prop)
  have hj := J_integrable h (show ContinuousOn g I from continuousOn_const)
  unfold J at *
  rw [he,integral_const_mul,integral_add hi (hj.const_mul _),integral_const_mul]
  linarith only [congrArg (fun x => c*x) hu,congrArg (fun x => c*(1-B)*x) hg]

/-- Monotone tilting only decreases the uniform simplex mean of V. -/
theorem centre_bounds : centre p K ∈ I ∧ centre p K ≤ 2*p/((p:ℝ)+1) := by
  have hl := mono h (f := fun _ => 1) (g := id) continuousOn_const continuousOn_id
    (fun _ hx => hx.1)
  have hu := mono h (f := id) (g := fun _ => (p:ℝ)) continuousOn_id continuousOn_const
    (fun _ hx => hx.2)
  rw [const h] at hl hu
  refine ⟨⟨hl,hu⟩,?_⟩
  let B := 2*p/((p:ℝ)+1)
  have hB : B ∈ I := by
    have h₁ := hp₁ h
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hc : ContinuousOn (fun v => v-B) I := continuousOn_id.sub continuousOn_const
  have hr : E (fun v => v-B) ≤ 0 := by
    apply transfer_sign h hc
    have hm := J_mono h ((weight_cont h).mul hc)
      (g := fun v => weight p K B * (v-B)) (continuousOn_const.mul hc) (by
        intro v hv
        rcases le_total v B with hv'|hv'
        · exact mul_le_mul_of_nonpos_right (weight_anti h hv hB hv') (sub_nonpos.mpr hv')
        exact mul_le_mul_of_nonneg_right (weight_anti h hB hv hv') (sub_nonneg.mpr hv'))
    refine hm.trans_eq ?_
    rw [J_affine h,show 1+((p:ℝ)-1)/(p+1)-B = 0 by unfold B; field_simp; ring,mul_zero]
  rw [sub h (f := fun v => v) (g := fun _ => B) continuousOn_id continuousOn_const,const h] at hr
  exact sub_nonpos.mp hr

lemma centre_le : centre p K ≤ 2 :=
  (centre_bounds h).2.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

omit h in
lemma sq_cont (u : ℝ) : ContinuousOn (sq u) I := by unfold sq; fun_prop

lemma average_affine (u b c : ℝ) :
    E (fun v => b + c*(v-u)) = b + c*(centre p K-u) := by
  have hs : ContinuousOn (fun v => v-u) I := continuousOn_id.sub continuousOn_const
  rw [add h (f := fun _ => b) (g := fun v => c*(v-u)) continuousOn_const
    (continuousOn_const.mul hs),const h,mul,
    sub h (f := fun v => v) (g := fun _ => u) continuousOn_id continuousOn_const,const h]
  rfl

theorem square_shift (u : ℝ) : E (sq u) = variance p K + (centre p K-u)^2 := by
  let m := centre p K
  have he : sq u = fun v => ((m-u)^2 + (2*(m-u))*(v-m)) + sq m v := by
    funext v
    unfold sq
    ring
  rw [he,add h (by fun_prop) (sq_cont m),average_affine h]
  unfold variance m
  ring

lemma var_nonneg : 0 ≤ variance p K := by
  have he := mono h (f := fun _ => 0) continuousOn_const (sq_cont (centre p K))
    (fun _ _ => sq_nonneg _)
  rwa [const h] at he

/-- Squared displacement about the product-law centre simultaneously
bounds the variance and the mean shift. -/
lemma variance_bound {u B : ℝ} (hc : Certificate p K (sq u) B) :
    variance p K + (centre p K-u)^2 ≤ B := by
  rw [← square_shift h]
  exact certificate h (sq_cont u) hc

theorem product_bound {f : ℝ → ℝ} {m B : ℝ} (hm : 0 < m) (hf : ContinuousOn f I)
    (hc : Certificate p K f B) :
    product p K m (fun b => f (V b)*tilt p K m b) ≤ B * normalizer p K m := by
  have := certificate h hf hc
  rwa [product_transfer h hm,div_le_iff₀ (normalizer_pos h hm)] at this

lemma F_positive {v : ℝ} (hv : v ∈ I) : 0 < F p K v := by
  have hx := X_band h (zero_le_one.trans hv.1)
  exact rpow_pos_of_pos (sub_pos.mpr ((div_lt_one h.hn).mpr
    (sub_pos.mp (SignedTangent.rad_pos h.hn hx)))) _

lemma F_anti : AntitoneOn (F p K) I := by
  intro x hx y hy hxy
  have hx' := zero_le_one.trans hx.1
  have hy' := zero_le_one.trans hy.1
  have ht : X p K y ^ 2 ≤ X p K x ^ 2 := by
    rw [X_sq h hx',X_sq h hy']
    exact div_le_div_of_nonneg_left (by positivity) (arg_pos h hx')
      (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxy h.hd.le)
        h.hp.le) _)
  exact rpow_le_rpow_of_nonpos
    (sub_pos.mpr ((div_lt_one h.hn).mpr
      (sub_pos.mp (SignedTangent.rad_pos h.hn (X_band h hx')))))
    (sub_le_sub_left (div_le_div_of_nonneg_right ht h.hn.le) _)
    (by linarith [h.dim])

lemma F_cont : ContinuousOn (F p K) I := by
  have he : Set.EqOn (F p K)
      (fun v => (1-((N:ℝ)*A^2/(A+D*v/p))/(N:ℝ))^(-((N:ℝ)-1)/2)) I := by
    intro v hv
    simp only [F,angularG₀,X_sq h (zero_le_one.trans hv.1)]
  refine ContinuousOn.congr (ContinuousOn.rpow_const ?_ ?_) he
  · have hq : ContinuousOn (fun v => A+D*v/p) I := by fun_prop
    exact continuousOn_const.sub ((continuousOn_const.div hq
      (fun _ hx => (arg_pos h (zero_le_one.trans hx.1)).ne')).div_const _)
  intro v hv
  have hv' := zero_le_one.trans hv.1
  rw [← X_sq h hv']
  exact Or.inl (sub_pos.mpr ((div_lt_one h.hn).mpr
    (sub_pos.mp (SignedTangent.rad_pos h.hn (X_band h hv'))))).ne'

/-- Local curvature tests for the two response functions. -/
structure Shape (p : ℕ) (K k : ℝ) : Prop where
  k_pos : 0 < k
  diffG : ∀ x ∈ Set.Icc (1:ℝ) p, DifferentiableAt ℝ (G p K) x
  diffH : ∀ x ∈ Set.Icc (1:ℝ) p, DifferentiableAt ℝ (H p K) x
  slopeG : ∀ x ∈ Set.Icc (1:ℝ) p, 0 < deriv (G p K) x
  slopeH : ∀ x ∈ Set.Icc (1:ℝ) p, 0 < deriv (H p K) x
  diffG' : ∀ x ∈ Set.Icc (1:ℝ) p, DifferentiableAt ℝ (deriv (G p K)) x
  diffH' : ∀ x ∈ Set.Icc (1:ℝ) p, DifferentiableAt ℝ (deriv (H p K)) x
  concaveH : ∀ x ∈ Set.Icc (1:ℝ) p, deriv (deriv (H p K)) x ≤ 0
  concaveG : ∀ x ∈ Set.Icc (1:ℝ) p, deriv (deriv (G p K)) x ≤ 0
  boundG : ∀ x ∈ Set.Icc (1:ℝ) p, -(3/(2*k))*deriv (G p K) x ≤ deriv (deriv (G p K)) x
  boundH : ∀ x ∈ Set.Icc (1:ℝ) p, -(3/(2*k))*deriv (H p K) x ≤ deriv (deriv (H p K)) x
  ratio : deriv (G p K) 1 ≤ G p K 1 / (2*k)

omit h in
private lemma strict {f : ℝ → ℝ} (hd : ∀ v ∈ I, DifferentiableAt ℝ f v)
    (hs : ∀ v ∈ I, 0 < deriv f v) : StrictMonoOn f I :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => hs v (interior_subset hv))

omit h in
private lemma decreasing {f : ℝ → ℝ} (hd : ∀ v ∈ I, DifferentiableAt ℝ f v)
    (hs : ∀ v ∈ I, deriv f v ≤ 0) : AntitoneOn f I :=
  antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
    (fun v hv => (hd v (interior_subset hv)).differentiableWithinAt)
    (fun v hv => hs v (interior_subset hv))

omit h in
private lemma support {f g : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ v ∈ Set.Icc a b, HasDerivAt f (g v) v)
    (hd' : ∀ v ∈ Set.Icc a b, DifferentiableAt ℝ g v)
    (hs : ∀ v ∈ Set.Icc a b, 0 ≤ deriv g v)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    f x + g x * (y-x) ≤ f y := by
  have hi : MonotoneOn g (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun v hv => (hd' v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd' v (interior_subset hv)).differentiableWithinAt)
      (fun v hv => hs v (interior_subset hv))
  have step (u v : ℝ) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u < v) :
      g u * (v-u) ≤ f v - f u ∧ f v - f u ≤ g v * (v-u) := by
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g huv
      (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hd t (hsub (Set.Ioo_subset_Icc_self ht)))
    have hz' := hsub (Set.Ioo_subset_Icc_self hz)
    rw [eq_div_iff (sub_ne_zero.mpr huv.ne')] at he
    rw [← he]
    exact ⟨mul_le_mul_of_nonneg_right (hi hu hz' hz.1.le) (sub_nonneg.mpr huv.le),
      mul_le_mul_of_nonneg_right (hi hz' hv hz.2.le) (sub_nonneg.mpr huv.le)⟩
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · linarith only [(step x y hx hy hxy).1]
  · simp [hxy]
  linarith only [(step y x hy hx hxy).2]

omit h in
lemma quadratic_support {f : ℝ → ℝ} (hd : ∀ v ∈ I, DifferentiableAt ℝ f v)
    (hd' : ∀ v ∈ I, DifferentiableAt ℝ (deriv f) v)
    {b : ℝ} (hs : ∀ v ∈ I, -(2*b) ≤ deriv (deriv f) v)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    f x + deriv f x * (y-x) - b*(y-x)^2 ≤ f y := by
  let g := fun v => f v + b*v^2
  have dg (v : ℝ) (hv : v ∈ I) : HasDerivAt g (deriv f v + (2*b)*v) v :=
    ((hd v hv).hasDerivAt.add (((hasDerivAt_id' v).pow 2).const_mul b)).congr_deriv (by ring)
  let g' := fun v => deriv f v + (2*b)*v
  have he (v : ℝ) (hv : v ∈ I) : HasDerivAt g' (deriv (deriv f) v + 2*b) v :=
    ((hd' v hv).hasDerivAt.add ((hasDerivAt_id' v).const_mul (2*b))).congr_deriv (by ring)
  have hh := support (g := g') dg (fun u hu => (he u hu).differentiableAt)
    (fun u hu => by rw [(he u hu).deriv]; linarith [hs u hu]) hx hy
  unfold g' at hh
  unfold g at hh
  linarith only [hh]

local notation "M" => centre p K
local notation "U" => variance p K
local notation "f₀" => F p K
local notation "g₀" => G p K
local notation "h₀" => H p K
variable {k : ℝ} (s : Shape p K k)
include s

omit s in
private lemma X_cont : ContinuousOn (X p K) I := by
  have hq : ContinuousOn (fun v => A+D*v/p) I := by fun_prop
  exact (continuousOn_const.div hq (fun _ hx => (arg_pos h (zero_le_one.trans hx.1)).ne')).sqrt

omit s in
lemma G_cont : ContinuousOn g₀ I := by
  have hn := h.hn
  have hm : 2 < (N:ℝ)-1 := by linarith [h.dim]
  have hw (x) (hx : x ∈ SignedTangent.band N) : 0 < angularTailWeight N x :=
    mul_pos (div_pos (SignedTangent.rad_pos hn hx) hn) (SignedTangent.f_pos hn hx)
  have hc : Continuous (angularTailWeight N) :=
    ((show Continuous (SignedTangent.rad N) by unfold SignedTangent.rad; fun_prop).div_const _).mul
      (SignedTangent.f_cont N hm)
  have hM : ContinuousOn (angularM N) (SignedTangent.band N) := by
    refine ((SignedTangent.q_cont N hm).continuousOn.div hc.continuousOn
      (fun x hx => (hw x hx).ne')).congr ?_
    intro x hx
    exact (eq_div_iff (hw x hx).ne').mpr ((mul_comm _ _).trans
      (angular_tail_mass h.dim hx))
  exact hM.comp (X_cont h) (fun _ hv => X_band h (zero_le_one.trans hv.1))

omit s in
lemma H_cont : ContinuousOn h₀ I := by
  have hc : ContinuousOn (fun x => SignedTangent.L N x / SignedTangent.H N x)
      (SignedTangent.band N) := fun _ hx =>
    ((SignedTangent.L_deriv h.dim hx).continuousAt.div
      (SignedTangent.H_deriv h.dim hx).continuousAt
      (SignedTangent.H_pos h.dim hx).ne').continuousWithinAt
  exact hc.comp (X_cont h) (fun _ hv => X_band h (zero_le_one.trans hv.1))

omit s in
lemma G_positive {v : ℝ} (hv : v ∈ I) : 0 < g₀ v :=
  ConeTransfer.mass_pos_ray h.dim (X_band h (zero_le_one.trans hv.1))

omit h in
lemma H_tangent {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) :
    h₀ v ≤ h₀ u + deriv h₀ u*(v-u) := by
  have hu' (x : ℝ) (hx : x ∈ I) := (s.diffH x hx).hasDerivAt.neg
  have hv' (x : ℝ) (hx : x ∈ I) := (s.diffH' x hx).hasDerivAt.neg
  have hi := support (g := -deriv h₀) hu'
    (fun x hx => (hv' x hx).differentiableAt)
    (fun x hx => by rw [(hv' x hx).deriv]; exact neg_nonneg.mpr (s.concaveH x hx)) hu hv
  simp only [Pi.neg_apply] at hi
  linarith only [hi]

theorem reference_le {u : ℝ} (hu : u ∈ I) (he : h₀ u = 1/K) : u ≤ M := by
  have hm := (centre_bounds h).1
  have ht := mono h (H_cont h)
    (g := fun v => h₀ M + deriv h₀ M*(v-M)) (by fun_prop)
    (fun _ hv => H_tangent s hm hv)
  rw [response_mean h,average_affine h,sub_self,mul_zero,add_zero,← he] at ht
  exact le_of_not_gt (fun hg => (not_lt_of_ge ht) (strict s.diffH s.slopeH hm hu hg))

omit s in
private lemma lower_mean {f : ℝ → ℝ} (hd : ∀ v ∈ I, DifferentiableAt ℝ f v)
    (hd' : ∀ v ∈ I, DifferentiableAt ℝ (deriv f) v)
    {b : ℝ} (hb : ∀ v ∈ I, -(2*b) ≤ deriv (deriv f) v) :
    f M - b*U ≤ E f := by
  let g := fun v => f M + deriv f M*(v-M)
  have hc : ContinuousOn g I := by unfold g; fun_prop
  have hd₁ : ContinuousOn (fun v => b*sq M v) I := continuousOn_const.mul (sq_cont M)
  have ht := mono h (f := fun v => g v - b*sq M v) (g := f) (hc.sub hd₁)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun _ hv => quadratic_support hd hd' hb (centre_bounds h).1 hv)
  rw [sub h hc hd₁,mul] at ht
  unfold g at ht
  rw [average_affine h,sub_self,mul_zero,add_zero] at ht
  exact ht

def sigma (k : ℝ) := 3/(8*k^2)

/-- Taylor with the first-order term centred at the *true* mean. -/
theorem denominator : 1 - sigma k * U ≤ E g₀ / g₀ M := by
  have hm := (centre_bounds h).1
  have h₁ : (1:ℝ) ∈ I := ⟨le_rfl,hp₁ h⟩
  have hk := s.k_pos
  have hle := (strict s.diffG s.slopeG).monotoneOn h₁ hm hm.1
  have hb (v : ℝ) (hv : v ∈ I) : -(2*(sigma k*g₀ M)) ≤ deriv (deriv g₀) v := by
    have hi := (decreasing s.diffG' s.concaveG h₁ hv hv.1).trans
      (s.ratio.trans (div_le_div_of_nonneg_right hle (by positivity)))
    calc
      _ = -(3/(2*k)) * (g₀ M/(2*k)) := by unfold sigma; field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonpos_left hi (by exact neg_nonpos.mpr (by positivity))).trans
        (s.boundG v hv)
  rw [le_div_iff₀ (G_positive h hm)]
  linarith only [lower_mean h s.diffG s.diffG' hb]

/-- On [1,2], the local slope at the mean differs from the maximal
slope by at most 3/14 of that maximum. This avoids exponential rounding. -/
theorem reference_shift (hk : 7 ≤ k) {u : ℝ} (hu : u ∈ I) (he : h₀ u = 1/K) :
    M-u ≤ U/7 := by
  have hm := (centre_bounds h).1
  have h₁ : (1:ℝ) ∈ I := ⟨le_rfl,hp₁ h⟩
  have hc : 3/(2*k) ≤ 3/14 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hp := s.slopeH 1 h₁
  let c := (3/14)*deriv h₀ 1
  have hlow (v : ℝ) (hv : v ∈ I) : -c ≤ deriv (deriv h₀) v := by
    refine le_trans ?_ (s.boundH v hv)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul hc (decreasing s.diffH' s.concaveH h₁ hv hv.1)
      (s.slopeH v hv).le (by norm_num))
  have aux (v : ℝ) (hv : v ∈ I) := (s.diffH' v hv).hasDerivAt.add
    ((hasDerivAt_id' v).const_mul c)
  have hmono : MonotoneOn (deriv h₀ + fun v => c*v) I :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun v hv => (aux v hv).continuousAt.continuousWithinAt)
      (fun v hv => (aux v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      (fun v hv => by rw [(aux v (interior_subset hv)).deriv]; linarith [hlow v (interior_subset hv)])
  have hsl := hmono h₁ hm hm.1
  simp only [Pi.add_apply] at hsl
  have ht : c/2 ≤ deriv h₀ M/7 := by
    have h₂ := mul_le_mul_of_nonneg_left (centre_le h) (by positivity : 0 ≤ c)
    unfold c at *
    linarith only [h₂,hsl,hp]
  have hc' := lower_mean h s.diffH s.diffH' (b := c/2)
    (fun v hv => by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact hlow v hv)
  rw [response_mean h,← he] at hc'
  apply le_of_mul_le_mul_left _ (s.slopeH M hm)
  linarith only [H_tangent s hm hu,hc',mul_le_mul_of_nonneg_right ht (var_nonneg h)]

theorem reference_lower (hk : 7 ≤ k) {u B S : ℝ} (hu : u ∈ I) (he : h₀ u = 1/K)
    (hc : Certificate p K (sq S) B) : S - √B - B/7 ≤ u := by
  have hb := variance_bound h hc
  have hm : (M-S)^2 ≤ B := by linarith [var_nonneg h]
  have hp : 0 ≤ B := (sq_nonneg _).trans hm
  have hs := (sq_le_sq₀ (abs_nonneg (M-S)) (sqrt_nonneg B)).mp
    (by rw [sq_abs,sq_sqrt hp]; exact hm)
  linarith only [hb,neg_le_abs (M-S),hs,reference_shift h s hk hu he,sq_nonneg (M-S)]

omit s
/-- The one-sided correction is centred initially at the trial value S. -/
def leftCube (u v : ℝ) := max (u-v) 0 ^ 3

omit h in
lemma cube_cont (u : ℝ) : ContinuousOn (leftCube u) I := by unfold leftCube; fun_prop

omit h in
private lemma cube_le {m S : ℝ} (hm : S ≤ m) (v : ℝ) :
    leftCube m v ≤ leftCube S v + ((m-v)^3-(S-v)^3) := by
  unfold leftCube
  rcases le_total v S with hv|hv
  · rw [max_eq_left (sub_nonneg.mpr (hv.trans hm)),max_eq_left (sub_nonneg.mpr hv)]
    linarith
  rw [max_eq_right (sub_nonpos.mpr hv)]
  rcases le_total v m with hv'|hv'
  · rw [max_eq_left (sub_nonneg.mpr hv')]
    have hneg : (S-v)^3 ≤ 0 := by
      rw [show (S-v)^3 = -(v-S)^3 by ring]
      exact neg_nonpos.mpr (pow_nonneg (sub_nonneg.mpr hv) _)
    linarith
  rw [max_eq_right (sub_nonpos.mpr hv')]
  have hh := (show Odd 3 by decide).strictMono_pow.monotone (sub_le_sub_right hm v)
  linarith

theorem shift_cube (S : ℝ) :
    E (leftCube M) ≤ E (leftCube S) + 3*|M-S| * E (sq S) := by
  have h₂ : 0 ≤ E (sq S) := by rw [square_shift h]; exact add_nonneg (var_nonneg h) (sq_nonneg _)
  rcases le_total M S with hl|hl
  · refine (mono h (cube_cont M) (cube_cont S) ?_).trans (le_add_of_nonneg_right (by positivity))
    exact fun _ _ => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub_right hl _) le_rfl) 3
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  let d := M-S
  let c := fun v => d^3 + (3*d^2)*(v-M)
  let b := fun v => 3*d*sq M v
  have hc : ContinuousOn c I := by unfold c; fun_prop
  have hb : ContinuousOn b I := continuousOn_const.mul (sq_cont M)
  have hm := mono h (cube_cont M)
    (g := fun v => leftCube S v + (c v + b v)) ((cube_cont S).add (hc.add hb)) (by
      intro v _
      refine (cube_le hl v).trans_eq ?_
      unfold b c d sq
      ring)
  rw [add h (f := leftCube S) (g := fun v => c v+b v) (cube_cont S) (hc.add hb),
    add h hc hb] at hm
  unfold c b at hm
  rw [average_affine h,sub_self,mul_zero,add_zero,mul] at hm
  rw [square_shift h]
  unfold d at hm
  unfold variance
  linarith only [hm,pow_nonneg (sub_nonneg.mpr hl) 3]

/-- The expression in the A estimate after completing the square. -/
def lossA (B C : ℝ) := 0.125*B + 0.024*C + 2*0.072^2*B^2

/-- The pointwise remainder in A. -/
def TaylorA (p : ℕ) (K : ℝ) :=
  ∀ u ∈ Set.Icc (1:ℝ) 2, ∀ v ∈ Set.Icc (1:ℝ) p,
    F p K v ≤ (F p K u + deriv (F p K) u*(v-u)) +
      F p K u*(0.125*sq u v + 0.024*leftCube u v)

theorem numeratorA {S B C : ℝ} (ht : TaylorA p K) (h₂ : Certificate p K (sq S) B)
    (h₃ : Certificate p K (leftCube S) C) :
    E f₀ / f₀ M ≤ 1 + lossA B C := by
  have hm := (centre_bounds h).1
  have hf := F_positive h hm
  let l := fun v => f₀ M + deriv f₀ M*(v-M)
  let r := fun v => 0.125*sq M v + 0.024*leftCube M v
  have hl : ContinuousOn l I := by unfold l; fun_prop
  have hu : ContinuousOn (fun v => 0.125*sq M v) I := continuousOn_const.mul (sq_cont M)
  have hv : ContinuousOn (fun v => 0.024*leftCube M v) I := continuousOn_const.mul (cube_cont M)
  have hr : ContinuousOn (fun v => f₀ M*r v) I := continuousOn_const.mul (hu.add hv)
  have he := mono h (F_cont h) (g := fun v => l v+f₀ M*r v) (hl.add hr)
    (ht M ⟨hm.1,centre_le h⟩)
  rw [add h hl hr,mul] at he
  unfold l r at he
  rw [average_affine h,sub_self,mul_zero,add_zero,add h hu hv,mul,mul] at he
  have hsq := variance_bound h h₂
  have hc := certificate h (cube_cont S) h₃
  have hcb := (shift_cube h S).trans (add_le_add hc
    (mul_le_mul_of_nonneg_left (certificate h (sq_cont S) h₂) (by positivity)))
  have hcost : 0.125*U + 0.024*E (leftCube M) ≤ lossA B C := by
    unfold lossA
    have hq := sq_nonneg (|M-S| - 4*0.072*B)
    rw [sub_sq,sq_abs] at hq
    linarith only [hsq,hcb,hq]
  rw [div_le_iff₀ hf]
  refine he.trans ?_
  unfold variance at hcost
  linarith only [mul_le_mul_of_nonneg_left hcost hf.le]

/-- The pointwise Taylor controls for the weighted moment in B. -/
structure TaylorB (p : ℕ) (K S J b : ℝ) (R : ℝ → ℝ) : Prop where
  window : S ∈ Set.Icc (1:ℝ) p
  cont : ContinuousOn R (Set.Icc (1:ℝ) p)
  coef : 0 ≤ J
  curvature : 0 < b
  major : ∀ v ∈ Set.Icc (1:ℝ) p,
    F p K v ≤ (F p K S + deriv (F p K) S * (v-S)) + F p K S * J * R v
  minor : ∀ v ∈ Set.Icc (1:ℝ) 2,
    F p K S + deriv (F p K) S * (v-S) + b * (v-S)^2 * F p K v ≤ F p K v
  ratio : ∀ v ∈ Set.Icc (1:ℝ) 2, F p K S ≤ (1+0.65*|v-S|)*F p K v

def lossB (L b : ℝ) := L + (0.65*L)^2 / (4*b)

theorem numeratorB {S J b C : ℝ} {R : ℝ → ℝ} (ht : TaylorB p K S J b R)
    (hC : 0 ≤ C) (hc : Certificate p K R C) :
    E f₀ / f₀ M ≤ 1 + lossB (J*C) b := by
  have hm := (centre_bounds h).1
  have hm' : M ∈ Set.Icc (1:ℝ) 2 := ⟨hm.1,centre_le h⟩
  have hf := F_positive h hm
  let l := fun v => f₀ S + deriv f₀ S*(v-S)
  have hl : ContinuousOn l I := by unfold l; fun_prop
  have hr : ContinuousOn (fun v => f₀ S*J*R v) I := continuousOn_const.mul ht.cont
  have he := mono h (F_cont h) (g := fun v => l v+f₀ S*J*R v) (hl.add hr) ht.major
  rw [add h hl hr,mul] at he
  unfold l at he
  rw [average_affine h] at he
  have hu := mul_le_mul_of_nonneg_left (certificate h ht.cont hc)
    (mul_nonneg (F_positive h ht.window).le ht.coef)
  have hx := mul_le_mul_of_nonneg_right (ht.ratio M hm') (mul_nonneg ht.coef hC)
  have hq : 0.65*(J*C)*|M-S| - b*(M-S)^2 ≤ (0.65*(J*C))^2/(4*b) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) ht.curvature)]
    have hsq := sq_nonneg (2*b*|M-S| - 0.65*(J*C))
    rw [sub_sq,mul_pow,sq_abs] at hsq
    linarith only [hsq]
  rw [div_le_iff₀ hf,lossB]
  linarith only [he,hu,hx,ht.minor M hm',mul_le_mul_of_nonneg_right hq hf.le]

include s
/-- General regular-price comparison, with the two tangent corrections
absorbed at the same true mean. -/
theorem compare {q₀ t δ₀ S B L : ℝ} (ht : t ∈ SignedTangent.band N)
    (ht₀ : 0 < t) (he : SignedTangent.H N t = K * SignedTangent.L N t)
    (hq : q₀ = SignedPerpLaw.tail N (t/√(N:ℝ))) (hc : Certificate p K (sq S) B)
    (hnum : E f₀ / f₀ M ≤ 1 + L) (hd : 0 ≤ 1+δ₀)
    (test : 1+L ≤ (1+δ₀)*(1-sigma k*B)) :
    q₀ * regularPrice N K / N - 1 ≤ δ₀ := by
  obtain ⟨u,hu,hu',_,hr⟩ := reference h ht ht₀ he
  have hm := (centre_bounds h).1
  have hs := reference_le h s hu hu'
  have h₂ : U ≤ B := by linarith only [variance_bound h hc,sq_nonneg (M-S)]
  have hG := (strict s.diffG s.slopeG).monotoneOn hu hm hs
  have hF := F_anti h hu hm hs
  have hp : 0 ≤ E f₀ := by
    have hh := mono h (f := fun _ => 0) continuousOn_const (F_cont h)
      (fun _ hv => (F_positive h hv).le)
    rwa [const h] at hh
  have hn : 0 ≤ sigma k := by unfold sigma; positivity
  rw [hq,hr,sub_le_iff_le_add,add_comm δ₀,div_le_iff₀ (div_pos (G_pos h) (G_positive h hu))]
  refine (div_le_div_of_nonneg_left hp (F_positive h hm) hF).trans
    (hnum.trans (test.trans (mul_le_mul_of_nonneg_left ?_ hd)))
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left h₂ hn) _).trans
    ((denominator h s).trans (div_le_div_of_nonneg_left (G_pos h).le (G_positive h hu) hG))

theorem regularB_bound {q₀ t δ₀ S B J b C : ℝ} {R : ℝ → ℝ} (ht : t ∈ SignedTangent.band N)
    (ht₀ : 0 < t) (he : SignedTangent.H N t = K * SignedTangent.L N t)
    (hq : q₀ = SignedPerpLaw.tail N (t/√(N:ℝ))) (hf : TaylorB p K S J b R)
    (h₂ : Certificate p K (sq S) B) (hC : 0 ≤ C) (hc : Certificate p K R C)
    (hd : 0 ≤ 1+δ₀) (test : 1+lossB (J*C) b ≤ (1+δ₀)*(1-sigma k*B)) :
    q₀ * regularPrice N K / N - 1 ≤ δ₀ :=
  compare h s ht ht₀ he hq h₂ (numeratorB h hf hC hc) hd test

omit s

/-- An alternative scalar test that cancels the response before taking a
majorant, so no derivative or moment side conditions are needed. -/
def residual (p : ℕ) (K t δ β v : ℝ) :=
  (angularG₀ (p+1) t)⁻¹ * F p K v - ((1+δ)/(angularM (p+1) t)) * G p K v -
    β * (H p K v - 1/K)

theorem regular_certified {q₀ t δ β : ℝ} (ht : t ∈ SignedTangent.band N)
    (hq : q₀ = SignedPerpLaw.tail N (t/√(N:ℝ)))
    (test : Certificate p K (residual p K t δ β) 0) :
    q₀ * regularPrice N K / N - 1 ≤ δ := by
  let a := (angularG₀ N t)⁻¹
  let b := (1+δ)/(angularM N t)
  have hl : ContinuousOn (fun v => a*f₀ v) I := continuousOn_const.mul (F_cont h)
  have hr : ContinuousOn (fun v => b*g₀ v) I := continuousOn_const.mul (G_cont h)
  have hu : ContinuousOn (fun v => h₀ v - 1/K) I := (H_cont h).sub continuousOn_const
  have hv : ContinuousOn (fun v => β*(h₀ v - 1/K)) I := continuousOn_const.mul hu
  have hd : ContinuousOn (fun v => a*f₀ v - b*g₀ v) I := hl.sub hr
  have he := certificate h (show ContinuousOn (residual p K t δ β) I from hd.sub hv) test
  change E (fun v => a*f₀ v - b*g₀ v - β*(h₀ v-1/K)) ≤ 0 at he
  rw [sub h hd hv,sub h hl hr,mul,mul,mul,sub h (H_cont h) continuousOn_const,
    response_mean h,const h,sub_self,mul_zero,sub_zero] at he
  apply regular h ht hq
  unfold a b at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

omit h in
private lemma exp_remainder {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    exp (x/2) ≤ 1 + x/2 + 0.125*x^2 + 0.024*x^3 := by
  let P := fun t : ℝ => 1 + t/2 + t^2/8 + t^3/48 + 19*t^4/6000
  let P' := fun t : ℝ => 1/2 + t/4 + t^2/16 + 19*t^3/1500
  have hd (t : ℝ) : HasDerivAt P (P' t) t := by
    have h₁ := hasDerivAt_id' t
    exact ((((((h₁.div_const 2).const_add 1).add ((h₁.pow 2).div_const 8)).add
      ((h₁.pow 3).div_const 48)).add (((h₁.pow 4).const_mul 19).div_const 6000))).congr_deriv
      (by unfold P'; ring)
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ P' t - P t/2 := by
    unfold P P'
    linarith only [pow_nonneg ht.1 3,mul_le_mul_of_nonneg_right ht.2 (pow_nonneg ht.1 3)]
  have hd' (t : ℝ) : HasDerivAt (fun v => P v * exp (-(v/2)))
      ((P' t - P t/2)*exp (-(t/2))) t :=
    ((hd t).mul ((hasDerivAt_id' t).div_const 2).neg.exp).congr_deriv (by
      simp only [Pi.neg_apply]; ring)
  have hm : MonotoneOn (fun v => P v * exp (-(v/2))) (Set.Icc (0:ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun v _ => (hd' v).continuousAt.continuousWithinAt)
      (fun v _ => (hd' v).differentiableAt.differentiableWithinAt)
      (fun v hv => by rw [(hd' v).deriv]; exact mul_nonneg (hs v (interior_subset hv)) (exp_pos _).le)
  have hh := hm (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
  dsimp only at hh
  rw [show P 0 = 1 by unfold P; norm_num,zero_div,neg_zero,exp_zero,one_mul,exp_neg,
    ← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul] at hh
  unfold P at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hx.2 (pow_nonneg hx.1 3)]

/-- Differential version of the A Taylor estimate. -/
theorem taylorA_of_derivatives
    (hd : ∀ v ∈ I, DifferentiableAt ℝ f₀ v)
    (hd' : ∀ v ∈ I, DifferentiableAt ℝ (deriv f₀) v)
    (hs : ∀ v ∈ I, -f₀ v/2 ≤ deriv f₀ v)
    (hc : ∀ v ∈ I, deriv (deriv f₀) v ≤ f₀ v/4) : TaylorA p K := by
  have h₂ : (2:ℝ) ≤ p := by have := h.dim; push_cast at this; linarith
  intro u hu v hv
  have hu' : u ∈ I := ⟨hu.1,hu.2.trans h₂⟩
  have hp := F_positive h hu'
  let r := fun x => f₀ x*exp (x/2)
  have hr (x : ℝ) (hx : x ∈ I) : HasDerivAt r ((deriv f₀ x + f₀ x/2)*exp (x/2)) x :=
    ((hd x hx).hasDerivAt.mul ((hasDerivAt_id' x).div_const 2).exp).congr_deriv (by ring)
  have hm : MonotoneOn r I :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hr x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hr x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hr x (interior_subset hx)).deriv]
        exact mul_nonneg (by linarith [hs x (interior_subset hx)]) (exp_pos _).le)
  unfold sq leftCube
  rcases le_total v u with hvu|huv
  · let e := fun x => f₀ u * exp ((u-x)/2)
    have he (x : ℝ) : HasDerivAt e (-e x/2) x :=
      (((((hasDerivAt_id' x).const_sub u).div_const 2).exp).const_mul (f₀ u)).congr_deriv
        (by unfold e; ring)
    have hsub : Set.Icc v u ⊆ I := Set.Icc_subset_Icc hv.1 hu'.2
    have hle (x : ℝ) (hx : x ∈ Set.Icc v u) : f₀ x ≤ e x := by
      unfold e
      rw [sub_div,exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
      exact hm (hsub hx) hu' hx.2
    let g := fun x => -e x/2 - deriv f₀ x
    have hder (x : ℝ) (hx : x ∈ Set.Icc v u) :
        HasDerivAt g (e x/4 - deriv (deriv f₀) x) x :=
      (((he x).neg.div_const 2).sub (hd' x (hsub hx)).hasDerivAt).congr_deriv (by ring)
    have ht := support (g := g)
      (fun x hx => (he x).sub (hd x (hsub hx)).hasDerivAt)
      (fun x hx => (hder x hx).differentiableAt)
      (fun x hx => by rw [(hder x hx).deriv]; linarith [hc x (hsub hx),hle x hx])
      (Set.right_mem_Icc.mpr hvu) (Set.left_mem_Icc.mpr hvu)
    simp only [Pi.sub_apply,g,e,sub_self,zero_div,exp_zero,mul_one] at ht
    rw [max_eq_left (sub_nonneg.mpr hvu)]
    have hh := exp_remainder (x := u-v) ⟨sub_nonneg.mpr hvu,by linarith [hu.2,hv.1]⟩
    linarith only [ht,mul_le_mul_of_nonneg_left hh hp.le]
  let g := fun x => f₀ u*x/4 - deriv f₀ x
  have hsub : Set.Icc u v ⊆ I := Set.Icc_subset_Icc hu'.1 hv.2
  have hd₁ (x : ℝ) (hx : x ∈ Set.Icc u v) :
      HasDerivAt (fun y => f₀ u*y^2/8 - f₀ y) (g x) x :=
    (((((hasDerivAt_id' x).pow 2).const_mul (f₀ u)).div_const 8).sub
      (hd x (hsub hx)).hasDerivAt).congr_deriv (by unfold g; ring)
  have hd₂ (x : ℝ) (hx : x ∈ Set.Icc u v) :
      HasDerivAt g (f₀ u/4 - deriv (deriv f₀) x) x :=
    ((((hasDerivAt_id' x).const_mul (f₀ u)).div_const 4).sub
      (hd' x (hsub hx)).hasDerivAt).congr_deriv (by ring)
  have ht := support (g := g) hd₁ (fun x hx => (hd₂ x hx).differentiableAt)
    (fun x hx => by
      rw [(hd₂ x hx).deriv]
      linarith only [hc x (hsub hx),F_anti h hu' (hsub hx) hx.1])
    (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv)
  rw [max_eq_right (sub_nonpos.mpr huv)]
  unfold g at ht
  linarith only [ht]

local notation "L" => ((p:ℝ)*A)

/-- The negative logarithmic derivative of F. -/
def speed (p : ℕ) (K v : ℝ) :=
  let l := (p:ℝ)*regularA (p+1:ℕ) K
  (l/(l+regularD (p+1:ℕ) K*v)) * (l/(l+v)) / 2

private lemma lpos : 0 < L := mul_pos h.hp h.ha

private lemma factorization {v : ℝ} (hv : 0 < v) :
    f₀ v = (D*(L+v)/(L+D*v))^(-(p:ℝ)/2) := by
  have hd := h.hd
  have hp := h.hp
  have hl := lpos h
  have hn := h.hn
  rw [F,angularG₀,X_sq h hv.le,show (N:ℝ)-1 = (p:ℝ) by push_cast; ring]
  congr 1
  have hz : 0 < L+D*v := by positivity
  rw [show A+D*v/p = (L+D*v)/p by field_simp,div_right_comm,
    mul_div_cancel_left₀ _ hn.ne',div_div_eq_mul_div]
  exact (show 1-A^2*p/(L+D*v) = (L+D*v-A^2*p)/(L+D*v) by
    rw [sub_div,div_self hz.ne']).trans (congrArg (· / (L+D*v)) (by
      linear_combination -(p*A)*h.da))

theorem F_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt f₀ (-speed p K v*f₀ v) v := by
  have hd := h.hd
  have hp := h.hp
  have hl := lpos h
  let r := fun x => D*(L+x)/(L+D*x)
  have hr : 0 < r v := by unfold r; positivity
  have hi := hasDerivAt_id' v
  have dr : HasDerivAt r (D*(L*A)/(L+D*v)^2) v := by
    apply HasDerivAt.congr_deriv ((((hi.const_add L).const_mul D).div
      ((hi.const_mul D).const_add L) (by positivity)))
    rw [show A = 1-D by linarith [h.da]]
    ring
  have he := dr.rpow_const (p := -(p:ℝ)/2) (Or.inl hr.ne')
  apply HasDerivAt.congr_of_eventuallyEq (he.congr_deriv ?_)
  · filter_upwards [lt_mem_nhds hv] with x hx
    exact factorization h hx
  rw [factorization h hv,rpow_sub_one hr.ne']
  unfold speed r
  field_simp

private lemma speed_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt (speed p K) (-speed p K v*(D/(L+D*v)+1/(L+v))) v := by
  have hd := h.hd
  have hl := lpos h
  have hi := hasDerivAt_id' v
  have h₁ := (hasDerivAt_const v L).div ((hi.const_mul D).const_add L) (by positivity)
  have h₂ := (hasDerivAt_const v L).div (hi.const_add L) (by positivity)
  exact ((h₁.mul h₂).div_const 2).congr_deriv (by
    simp only [Pi.div_apply,speed]
    field_simp
    ring)

theorem F_second {v : ℝ} (hv : 0 < v) : HasDerivAt (deriv f₀)
    ((speed p K v*(speed p K v + (D/(L+D*v)+1/(L+v))))*f₀ v) v := by
  have hd := ((speed_deriv h hv).neg.mul (F_deriv h hv))
  refine HasDerivAt.congr_of_eventuallyEq (hd.congr_deriv ?_) ?_
  · simp only [Pi.neg_apply]
    ring
  filter_upwards [lt_mem_nhds hv] with x hx
  exact (F_deriv h hx).deriv

omit h in
private lemma elementary {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) : (x*y)^2 + 2*(x*y)*(2-x-y) ≤ 1 := by
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
    (sub_nonneg.mpr hy.2)) (sub_nonneg.mpr hy.2)
  linarith only [sq_nonneg (1-x),sq_nonneg (x*(1-y)),he]

theorem F_curvature {v : ℝ} (hv : v ∈ I) :
    -f₀ v/2 ≤ deriv f₀ v ∧ deriv (deriv f₀) v ≤ f₀ v/4 := by
  have hv' := zero_lt_one.trans_le hv.1
  have hl := lpos h
  have hd := h.hd
  let x := L/(L+D*v)
  let y := L/(L+v)
  let z := D/(L+D*v)+1/(L+v)
  have hx : x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold x; positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩
  have hy : y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold y; positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right hv'.le)⟩
  have hz : z ≤ 2-x-y := by
    have hz' : z*v = 2-x-y := by unfold z x y; field_simp; ring
    rw [← hz']
    exact le_mul_of_one_le_right (by unfold z; positivity) hv.1
  have hg : speed p K v ≤ 1/2 :=
    div_le_div_of_nonneg_right ((mul_le_of_le_one_left hy.1 hx.2).trans hy.2) (by norm_num)
  have hc : speed p K v*(speed p K v + z) ≤ 1/4 := by
    change (x*y/2)*(x*y/2+z) ≤ 1/4
    linarith only [elementary hx hy,mul_le_mul_of_nonneg_left hz (mul_nonneg hx.1 hy.1)]
  rw [(F_deriv h hv').deriv,(F_second h hv').deriv]
  have hf := (F_positive h hv).le
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hg hf]
  change (speed p K v*(speed p K v + z))*f₀ v ≤ _
  linarith only [mul_le_mul_of_nonneg_right hc hf]

theorem taylorA : TaylorA p K :=
  taylorA_of_derivatives h
    (fun _ hv => (F_deriv h (zero_lt_one.trans_le hv.1)).differentiableAt)
    (fun _ hv => (F_second h (zero_lt_one.trans_le hv.1)).differentiableAt)
    (fun _ hv => (F_curvature h hv).1) (fun _ hv => (F_curvature h hv).2)

include s in
theorem regularA_bound {q₀ t δ₀ S B C : ℝ} (ht : t ∈ SignedTangent.band N)
    (ht₀ : 0 < t) (he : SignedTangent.H N t = K * SignedTangent.L N t)
    (hq : q₀ = SignedPerpLaw.tail N (t/√(N:ℝ))) (h₂ : Certificate p K (sq S) B)
    (h₃ : Certificate p K (leftCube S) C)
    (hd : 0 ≤ 1+δ₀) (test : 1+lossA B C ≤ (1+δ₀)*(1-sigma k*B)) :
    q₀ * regularPrice N K / N - 1 ≤ δ₀ :=
  compare h s ht ht₀ he hq h₂ (numeratorA h (taylorA h) h₂ h₃) hd test

private lemma small : Set.Icc (1:ℝ) 2 ⊆ I := by
  have := h.dim
  push_cast at this
  exact Set.Icc_subset_Icc le_rfl (by linarith)

lemma F_ratio {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≤ v) :
    f₀ u ≤ exp ((v-u)/2) * f₀ v := by
  let r := fun x => f₀ x*exp (x/2)
  have hr (x : ℝ) (hx : x ∈ I) : HasDerivAt r ((deriv f₀ x + f₀ x/2)*exp (x/2)) x :=
    ((F_deriv h (zero_lt_one.trans_le hx.1)).differentiableAt.hasDerivAt.mul
      ((hasDerivAt_id' x).div_const 2).exp).congr_deriv (by ring)
  have hm : MonotoneOn r I :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hr x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hr x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hr x (interior_subset hx)).deriv]
        exact mul_nonneg (by linarith only [(F_curvature h (interior_subset hx)).1]) (exp_pos _).le)
  rw [mul_comm,sub_div,exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact hm hu hv huv

lemma ratio_small {u v : ℝ} (hu : u ∈ Set.Icc (1:ℝ) 2) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    f₀ u ≤ (1+0.65*|v-u|)*f₀ v := by
  have hu' := small h hu
  have hv' := small h hv
  have hf := (F_positive h hv').le
  rcases le_total u v with huv|huv
  · refine (F_ratio h hu' hv' huv).trans (mul_le_mul_of_nonneg_right ?_ hf)
    have hx : v-u ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr huv,by linarith [hu.1,hv.2]⟩
    rw [abs_of_nonneg hx.1]
    linarith only [exp_remainder hx,hx.1,
      mul_le_mul_of_nonneg_right hx.2 hx.1,mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (v-u))]
  exact (F_anti h hv' hu' huv).trans (le_mul_of_one_le_left hf (le_add_of_nonneg_right (by positivity)))

private lemma speed_min {x : ℝ} (hx : x ∈ Set.Icc (1:ℝ) 2) :
    0 ≤ speed p K 2 ∧ speed p K 2 ≤ speed p K x := by
  have hp := lpos h
  have hd := h.hd
  have hx' := zero_lt_one.trans_le hx.1
  unfold speed
  constructor
  · positivity
  refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ (by positivity) (by positivity)) (by norm_num)
  · exact div_le_div_of_nonneg_left hp.le (by positivity)
      (add_le_add_right (mul_le_mul_of_nonneg_left hx.2 hd.le) _)
  exact div_le_div_of_nonneg_left hp.le (by positivity) (add_le_add_right hx.2 _)

lemma F_lower_small {v x : ℝ} (hv : v ∈ Set.Icc (1:ℝ) 2) (hx : x ∈ Set.Icc (1:ℝ) 2) :
    exp (-(1/2)) * speed p K 2 ^ 2 * f₀ v ≤ deriv (deriv f₀) x := by
  have h₂ := small h (Set.right_mem_Icc.mpr (by norm_num : (1:ℝ) ≤ 2))
  have hf := F_positive h (small h hx)
  have hs : exp (-(1/2))*f₀ v ≤ f₀ x := by
    rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    refine (F_ratio h (small h hv) h₂ hv.2).trans (mul_le_mul ?_ (F_anti h (small h hx) h₂ hx.2)
      (F_positive h h₂).le (exp_pos _).le)
    exact exp_le_exp.mpr (by linarith [hv.1])
  have hsp := speed_min h hx
  have hz : 0 ≤ speed p K x := hsp.1.trans hsp.2
  have hl := lpos h
  have hd := h.hd
  have hx' := zero_lt_one.trans_le hx.1
  rw [(F_second h hx').deriv,mul_right_comm,mul_comm _ (speed p K 2 ^ 2)]
  refine mul_le_mul ?_ hs (mul_nonneg (exp_pos _).le (F_positive h (small h hv)).le)
    (by positivity)
  rw [pow_two]
  exact mul_le_mul hsp.2 (hsp.2.trans (le_add_of_nonneg_right (by positivity))) hsp.1 hz

/-- In B the endpoint lower-curvature test and a single upper
envelope suffice. The lower support and the ratio are not assumptions. -/
theorem taylorB_of_major {S J b : ℝ} {R : ℝ → ℝ} (hS : S ∈ Set.Icc (1:ℝ) 2)
    (hR : ContinuousOn R I) (hJ : 0 ≤ J) (hb : 0 < b)
    (hl : b ≤ exp (-(1/2)) * speed p K 2 ^ 2 / 2)
    (hm : ∀ v ∈ I, f₀ v ≤ (f₀ S + deriv f₀ S*(v-S)) + f₀ S*J*R v) :
    TaylorB p K S J b R := by
  refine ⟨small h hS,hR,hJ,hb,hm,?_,fun _ hv => ratio_small h hS hv⟩
  intro v hv
  let c := b*f₀ v
  let g := fun x => f₀ x - c*x^2
  let g' := fun x => deriv f₀ x - 2*c*x
  have dg (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : HasDerivAt g (g' x) x :=
    (((F_deriv h (zero_lt_one.trans_le hx.1)).differentiableAt.hasDerivAt).sub
      (((hasDerivAt_id' x).pow 2).const_mul c)).congr_deriv (by unfold g'; ring)
  have dg' (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) :
      HasDerivAt g' (deriv (deriv f₀) x - 2*c) x :=
    (((F_second h (zero_lt_one.trans_le hx.1)).differentiableAt.hasDerivAt).sub
      ((hasDerivAt_id' x).const_mul (2*c))).congr_deriv (by ring)
  have hh := support dg (fun x hx => (dg' x hx).differentiableAt)
    (fun x hx => by
      rw [(dg' x hx).deriv]
      unfold c
      linarith only [F_lower_small h hv hx,mul_le_mul_of_nonneg_right hl
        (F_positive h (small h hv)).le]) hS hv
  unfold g g' c at hh
  linarith only [hh]

/-- The two price regimes. The moment budgets B,C already include
the dimension divisor. Each certificate is one polynomial, a pointwise
bound on [1,p] and a finite sum test. -/
inductive Test (p : ℕ) (K δ : ℝ) : Prop where
  | caseA {k S B C : ℝ} (shape : Shape p K k)
      (square : Certificate p K (sq S) B)
      (cube : Certificate p K (leftCube S) C)
      (sign : 0 ≤ 1+δ)
      (check : 1+lossA B C ≤ (1+δ)*(1-sigma k*B)) : Test p K δ
  | caseB {k S B C J b : ℝ} {R : ℝ → ℝ} (shape : Shape p K k)
      (square : Certificate p K (sq S) B)
      (weighted : Certificate p K R C)
      (window : S ∈ Set.Icc (1:ℝ) 2)
      (cont : ContinuousOn R (Set.Icc (1:ℝ) p))
      (coef : 0 ≤ J) (budget : 0 ≤ C) (pos : 0 < b)
      (curvature : b ≤ exp (-(1/2)) * speed p K 2 ^ 2 / 2)
      (major : ∀ v ∈ Set.Icc (1:ℝ) p,
        F p K v ≤ F p K S*(1-speed p K S*(v-S)+J*R v))
      (sign : 0 ≤ 1+δ)
      (check : 1+lossB (J*C) b ≤ (1+δ)*(1-sigma k*B)) : Test p K δ

theorem Test.regular {t q₀ δ : ℝ} (ht : t ∈ SignedTangent.band N) (ht₀ : 0 < t)
    (he : SignedTangent.H N t = K * SignedTangent.L N t)
    (hq : q₀ = SignedPerpLaw.tail N (t/√(N:ℝ))) (test : Test p K δ) :
    q₀ * regularPrice N K / N - 1 ≤ δ := by
  cases test with
  | caseA shape square cube sign check =>
    exact regularA_bound h shape ht ht₀ he hq square cube sign check
  | caseB shape square weighted window cont coef budget pos curvature major sign check =>
    refine regularB_bound h shape ht ht₀ he hq
      (taylorB_of_major h window cont coef pos curvature ?_) square budget weighted sign check
    intro v hv
    rw [(F_deriv h (zero_lt_one.trans_le window.1)).deriv]
    linarith only [major v hv]

end SphericalCovering.SignedRegularMoments
