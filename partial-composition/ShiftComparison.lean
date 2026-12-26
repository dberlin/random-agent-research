module

public import TailFilters

/-! # Phase comparison for shifted products

We use the continuous phase starting at zero. For each coordinate the
nonlinearity at the negative sign is common to the two signs up to a
summable deterministic error. In particular no division by a vanishing
bias is needed. -/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology Real

namespace PartialComposition.ProductLaw.Tail.Shift

variable {I : Type} [Fintype I]

/-- Deviation of the negative-sign angular speed from its tangent,
relative to the centered sign coefficient. -/
def speed (h c u : ℝ) : ℝ := -(1 - Real.cos (h*u)) / (1 - c*Real.cos (h*u))

def bend (h c u : ℝ) := ∫ t in (0:ℝ)..u, speed h c t

lemma denom_pos {c : ℝ} (hc : |c| < 1) (v : ℝ) : 0 < 1 - c*Real.cos v := by
  have ht : |c*Real.cos v| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one _)).trans_lt hc
  exact sub_pos.mpr ((le_abs_self _).trans_lt ht)

lemma speed_continuous (h : ℝ) {c : ℝ} (hc : |c| < 1) : Continuous (speed h c) := by
  unfold speed
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => (denom_pos hc _).ne')

lemma bend_deriv (h : ℝ) {c : ℝ} (hc : |c| < 1) (u : ℝ) :
    HasDerivAt (bend h c) (speed h c u) u := by
  have ht := speed_continuous h hc
  exact intervalIntegral.integral_hasDerivAt_right (ht.intervalIntegrable _ _)
    ht.aestronglyMeasurable.stronglyMeasurableAtFilter ht.continuousAt

@[simp] lemma bend_zero (h c : ℝ) : bend h c 0 = 0 := by simp [bend]

lemma speed_le_two (h : ℝ) {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (u : ℝ) :
    |speed h c u| ≤ 2 := by
  have hp := denom_pos (show |c| < 1 by rwa [abs_of_nonneg hc]) (h*u)
  rw [speed, abs_div,abs_neg,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    div_le_iff₀ hp]
  have h1 := Real.cos_le_one (h*u)
  have h2 := Real.neg_one_le_cos (h*u)
  nlinarith [mul_nonneg hc (show 0 ≤ 1 - Real.cos (h*u) by linarith),
    mul_nonneg (sub_nonneg.mpr hc'.le) (show 0 ≤ 1 + Real.cos (h*u) by linarith)]

lemma one_sub_cos (u : ℝ) : 1 - Real.cos u ≤ u^2 / 2 := by
  have hsin : |Real.sin (u/2)| ≤ |u/2| := Real.abs_sin_le_abs
  have hsq := sq_le_sq.mpr hsin
  have hcos := Real.cos_two_mul' (u/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hcos
  nlinarith [Real.sin_sq_add_cos_sq (u/2)]

lemma speed_quadratic {h c s δ : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hc' : c < 1)
    (hsq : s^2 = 1-c^2) (hr : h ≤ δ*s) (u : ℝ) :
    |speed h c u| ≤ δ^2 * u^2 := by
  have hp := denom_pos (show |c| < 1 by rwa [abs_of_nonneg hc]) (h*u)
  rw [speed,abs_div,abs_neg,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),
    div_le_iff₀ hp]
  have h1 : s^2 ≤ 2*(1-c*Real.cos (h*u)) := by
    nlinarith [mul_le_of_le_one_right hc (Real.cos_le_one (h*u)),sq_nonneg (1-c)]
  have h2 : h^2 ≤ 2*δ^2*(1-c*Real.cos (h*u)) := by
    nlinarith [pow_le_pow_left₀ hh.le hr 2, mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)]
  nlinarith [one_sub_cos (h*u),mul_le_mul_of_nonneg_right h2 (sq_nonneg u)]

lemma bend_lipschitz {h c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (u v : ℝ) :
    |bend h c u - bend h c v| ≤ 2 * |u-v| := by
  have ht := speed_continuous h (show |c| < 1 by rwa [abs_of_nonneg hc])
  unfold bend
  rw [intervalIntegral.integral_interval_sub_left (ht.intervalIntegrable _ _)
    (ht.intervalIntegrable _ _)]
  simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := speed h c) (a := v) (b := u) (C := 2) (fun t _ => speed_le_two h hc hc' t)

lemma sign_abs (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]

lemma signed_lt {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (b : Bool) : |-(sgn b)*c| < 1 := by
  rw [abs_mul,abs_neg,sign_abs,one_mul,abs_of_nonneg hc]
  exact hc'

/-- Centered phase, including the sign-dependent remainder. -/
def angle (h c s : ℝ) (b : Bool) (u : ℝ) :=
  (-(sgn b-c) * (h*c/s)) * (u + bend h (-sgn b*c) u)

lemma angle_deriv {h c s : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hs : 0 < s)
    (hsq : s^2 = 1-c^2) (b : Bool) (u : ℝ) :
    HasDerivAt (angle h c s b) (h * (s / (1 + c*sgn b*Real.cos (h*u)) - s)) u := by
  have hp : 0 < 1 + c*sgn b*Real.cos (h*u) := by
    convert denom_pos (signed_lt hc hc' b) (h*u) using 1
    ring
  convert ((hasDerivAt_id' u).add (bend_deriv h (signed_lt hc hc' b) u)).const_mul
    (-(sgn b-c) * (h*c/s)) using 1
  · rfl
  unfold speed
  rw [show 1 - -sgn b*c*Real.cos (h*u) = 1 + c*sgn b*Real.cos (h*u) by ring]
  field_simp
  cases b <;> norm_num [sgn] <;> ring_nf <;> rw [hsq] <;> ring

lemma cis_zero : cis 0 = 1 := by simp [cis]

lemma cis_conj (v : ℝ) : starRingEnd ℂ (cis v) = cis (-v) := by
  simp [cis,← Complex.exp_conj]

lemma cis_cos (v : ℝ) : cis v + cis (-v) = 2*(Real.cos v : ℂ) := by
  have ht (t : ℝ) : cis t = (Real.cos t : ℂ) + (Real.sin t : ℂ)*Complex.I := by
    rw [cis,mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  rw [ht,ht,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg]
  ring

lemma cis_deriv {f : ℝ → ℝ} {d u : ℝ} (hf : HasDerivAt f d u) :
    HasDerivAt (fun t => cis (f t)) (Complex.I*d*cis (f u)) u := by
  unfold cis
  convert ((hf.ofReal_comp).const_mul Complex.I).cexp using 1
  ring

lemma cis_lipschitz (a b : ℝ) : ‖cis a - cis b‖ ≤ 2 * |a-b| := by
  by_cases hh : |a-b| ≤ 1
  · have h1 : cis a - cis b = (cis (a-b)-1)*cis b := by
      rw [sub_mul,one_mul,← cis_add,sub_add_cancel]
    rw [h1,norm_mul,norm_cis,mul_one,cis]
    have he : ‖Complex.I * ((a-b:ℝ):ℂ)‖ = |a-b| := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (he.trans_le hh)).trans_eq (by rw [he])
  · exact (norm_sub_le _ _).trans (by rw [norm_cis,norm_cis]; linarith)

lemma log_deriv_identity {a c s : ℝ} (hs : 0 < s) (hsq : s^2 = 1-c^2)
    (ha : a = c/(1+s)) (b : Bool) (v : ℝ) :
    (s : ℂ) * (a + (sgn b : ℂ)*cis v) * (1 + a*(sgn b : ℂ)*cis v) =
      (1-(a:ℂ)^2) * (sgn b : ℂ) * cis v * (1 + (c:ℂ)*(sgn b : ℂ)*(Real.cos v:ℂ)) := by
  have h1 : s * (1+a^2) = 1-a^2 := by
    rw [ha]
    field_simp
    linear_combination (1+s)*hsq
  have h2 : 2*s*a = (1-a^2)*c := by
    rw [ha]
    field_simp
    linear_combination c*hsq
  have h1' : (s:ℂ) * (1+(a:ℂ)^2) = 1-(a:ℂ)^2 := by exact_mod_cast h1
  have h2' : 2*(s:ℂ)*a = (1-(a:ℂ)^2)*c := by exact_mod_cast h2
  have hz : cis v ^ 2 + 1 = 2 * (Real.cos v : ℂ) * cis v := by
    rw [← cis_cos,add_mul,← cis_add (-v),neg_add_cancel,cis_zero,sq]
  cases b <;> simp only [sgn, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_neg,
    Complex.ofReal_one]
  · linear_combination (s:ℂ)*a*hz + (Real.cos v:ℂ)*cis v*h2' - cis v*h1'
  · linear_combination (s:ℂ)*a*hz + (Real.cos v:ℂ)*cis v*h2' + cis v*h1'

lemma blaschke_deriv {a c s h : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hs : 0 < s)
    (hsq : s^2 = 1-c^2) (ha : a = c/(1+s)) (b : Bool) (u : ℝ) :
    HasDerivAt (fun t => blaschke a b (cis (h*t)))
      (Complex.I * (h:ℂ) * (s / (1 + c*sgn b*(Real.cos (h*u):ℂ))) *
        blaschke a b (cis (h*u))) u := by
  have hd : 0 < 1 + c*sgn b*Real.cos (h*u) := by
    convert denom_pos (signed_lt hc hc' b) (h*u) using 1
    ring
  have hd' : 1 + (c:ℂ)*sgn b*(Real.cos (h*u):ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha1 : a < 1 := by rw [ha,div_lt_one (by positivity)]; linarith
  have hn := blaschke_den_ne_zero ha0 ha1 b (norm_cis (h*u)).le
  have hder : HasDerivAt (fun t => cis (h*t)) (Complex.I*h*cis (h*u)) u :=
    cis_deriv (by simpa using (hasDerivAt_id' u).const_mul h)
  convert (((hder.const_mul (sgn b:ℂ)).const_add (a:ℂ)).div
    ((hder.const_mul ((a:ℂ)*sgn b)).const_add 1) hn) using 1
  · rfl
  simp only [blaschke]
  apply mul_right_cancel₀ (pow_ne_zero 2 hn)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn),sq,← mul_assoc, mul_assoc _ (_ / _) _,
    div_mul_cancel₀ _ hn]
  field_simp [hd']
  linear_combination (h:ℂ)*log_deriv_identity hs hsq ha b (h*u)

lemma exact_phase {h c s : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hs : 0 < s)
    (hsq : s^2 = 1-c^2) (b : Bool) (u : ℝ) :
    (sgn b:ℂ) * cis (-s * (h*u)) * blaschke (c/(1+s)) b (cis (h*u)) =
      cis (angle h c s b u) := by
  let a := c/(1+s)
  let F := fun t => cis (-s * (h*t) - angle h c s b t) * blaschke a b (cis (h*t))
  have hd (t : ℝ) : HasDerivAt F 0 t := by
    have he : HasDerivAt (fun y => -s * (h*y) - angle h c s b y)
        (-(h*(s/(1+c*sgn b*Real.cos (h*t))))) t := by
      convert (((hasDerivAt_id' t).const_mul h).const_mul (-s)).sub
        (angle_deriv hc hc' hs hsq b t) using 1
      ring
    convert (cis_deriv he).mul (blaschke_deriv hc hc' hs hsq (show a = c/(1+s) from rfl) b t) using 1
    push_cast
    ring
  have hF := is_const_of_deriv_eq_zero (f := F) (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) u 0
  have hf0 : F 0 = (sgn b : ℂ) := by
    have ha0 : 0 ≤ a := by unfold a; positivity
    have ha1 : a < 1 := by unfold a; rw [div_lt_one (by positivity)]; linarith
    have hn := blaschke_den_ne_zero ha0 ha1 b (show ‖(1:ℂ)‖ ≤ 1 by simp)
    simp only [F,angle,mul_zero,bend_zero,add_zero,sub_zero,cis_zero,one_mul,blaschke]
    rw [div_eq_iff hn]
    cases b <;> norm_num [sgn]
    ring
  rw [hf0] at hF
  unfold F at hF
  have h1 := congrArg (fun z : ℂ => (sgn b:ℂ)*cis (angle h c s b u)*z) hF
  rw [mul_assoc,← mul_assoc (cis _),← cis_add,add_sub_cancel,
    mul_right_comm _ _ (sgn b:ℂ),← sq,show (sgn b:ℂ)^2=1 by exact_mod_cast sgn_sq b,
    one_mul,← mul_assoc] at h1
  exact h1

lemma speed_difference {c s : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hs : 0 < s)
    (hsq : s^2 = 1-c^2) (h u : ℝ) :
    |speed h (-c) u - speed h c u| ≤ c * (h*u)^2 / s^2 := by
  have hp := denom_pos (show |c| < 1 by rwa [abs_of_nonneg hc]) (h*u)
  have hn := denom_pos (show |-c| < 1 by rwa [abs_neg,abs_of_nonneg hc]) (h*u)
  have hd : s^2 ≤ (1- -c*Real.cos (h*u))*(1-c*Real.cos (h*u)) := by
    nlinarith [mul_le_mul_of_nonneg_left
      (show Real.cos (h*u)^2 ≤ 1 by nlinarith [Real.cos_le_one (h*u),Real.neg_one_le_cos (h*u)])
      (sq_nonneg c)]
  rw [speed,speed,div_sub_div _ _ hn.ne' hp.ne', abs_div,abs_of_pos (mul_pos hn hp)]
  rw [show -(1-Real.cos (h*u))*(1-c*Real.cos (h*u)) -
      (1- -c*Real.cos (h*u)) * -(1-Real.cos (h*u)) =
      2*c*(1-Real.cos (h*u))*Real.cos (h*u) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ 2*c*(1-Real.cos (h*u)) from mul_nonneg (by positivity)
      (sub_nonneg.mpr (Real.cos_le_one _)))]
  refine div_le_div₀ (by positivity) ?_ (by positivity) hd
  exact (mul_le_of_le_one_right (mul_nonneg (by positivity : 0 ≤ 2*c)
    (sub_nonneg.mpr (Real.cos_le_one (h*u)))) (Real.abs_cos_le_one _)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left (one_sub_cos (h*u)) hc])

lemma bend_difference {c s : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (hs : 0 < s)
    (hsq : s^2 = 1-c^2) (h u : ℝ) :
    |bend h (-c) u - bend h c u| ≤ c*(h*u)^2/s^2 * |u| := by
  have ht := speed_continuous h (show |c| < 1 by rwa [abs_of_nonneg hc])
  have ht' := speed_continuous h (show |-c| < 1 by rwa [abs_neg,abs_of_nonneg hc])
  unfold bend
  rw [← intervalIntegral.integral_sub (ht'.intervalIntegrable _ _) (ht.intervalIntegrable _ _)]
  have he (v : ℝ) (hv : v ∈ Set.uIoc 0 u) : ‖speed h (-c) v - speed h c v‖ ≤ c*(h*u)^2/s^2 := by
    have hv' : |v| ≤ |u| := by
      have hv1 := Set.uIoc_subset_uIcc hv
      rcases Set.mem_uIcc.mp hv1 with hh|hh
      · rw [abs_of_nonneg hh.1,abs_of_nonneg (hh.1.trans hh.2)]
        exact hh.2
      · rw [abs_of_nonpos hh.2,abs_of_nonpos (hh.1.trans hh.2)]
        exact neg_le_neg hh.1
    rw [Real.norm_eq_abs]
    refine (speed_difference hc hc' hs hsq h v).trans ?_
    rw [mul_pow,mul_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr hv') (sq_nonneg _)) hc) (sq_nonneg _)
  simpa only [Real.norm_eq_abs,sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const he

/-- Common nonlinear phase: the bias-dependent remainder is evaluated
at the negative sign for every site. -/
def phase (h c s : ℝ) (b : Bool) (u : ℝ) :=
  (-(sgn b-c) * (h*c/s)) * (u + bend h c u)

lemma angle_error {h c s δ : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hc' : c < 1) (hs : 0 < s)
    (hsq : s^2 = 1-c^2) (hd : 0 < δ) (hr : c = 0 ∨ h ≤ δ*s) (b : Bool) (u : ℝ) :
    |angle h c s b u - phase h c s b u| ≤ δ * (h^2*c^2) * |u|^3 := by
  rcases hr with rfl|hr
  · simp [angle,phase]
  cases b
  · simp [angle,phase,sgn]
    positivity
  unfold angle phase
  rw [← mul_sub,add_sub_add_left_eq_sub,show sgn true = 1 from rfl,
    neg_one_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hc'.le),
    abs_of_nonneg (by positivity : 0 ≤ h*c/s)]
  refine (mul_le_mul_of_nonneg_left (bend_difference hc hc' hs hsq h u)
    (mul_nonneg (sub_nonneg.mpr hc'.le) (by positivity : 0 ≤ h*c/s))).trans ?_
  have hq : h * (1-c) ≤ δ*s^3 := by
    calc _ ≤ h*s^2 := mul_le_mul_of_nonneg_left (by nlinarith) hh.le
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg s)]
  rw [mul_pow,← sq_abs u]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hq (pow_nonneg (abs_nonneg u) 3)]

def model (h c : I → ℝ) (x : Cube I) (U : I → ℝ) :=
  cis (∑ i, phase (h i) (c i) (coordS c i) (x i) (U i))

lemma packet_model {h c : I → ℝ} (hh : ∀ i, 0 < h i) (hc : ∀ i, 0 ≤ c i ∧ c i < 1)
    {δ : ℝ} (hd : 0 < δ) (hr : ∀ i, c i = 0 ∨ h i ≤ δ * coordS c i)
    (U : I → ℝ) (x : Cube I) (t : ℝ) :
    ‖packet h (coordS c) (parameter c) (fun i => h i * U i) x t -
      model h c x (fun i => t + U i)‖ ≤
    ∑ i, 2*δ * (h i^2*c i^2) * |t + U i|^3 := by
  have h1 (i : I) : 0 < coordS c i := Real.sqrt_pos_of_pos (by nlinarith [(hc i).1,(hc i).2])
  have h2 (i : I) : coordS c i ^ 2 = 1-c i^2 :=
    Real.sq_sqrt (by nlinarith [(hc i).1,(hc i).2])
  have he : packet h (coordS c) (parameter c) (fun i => h i * U i) x t =
      ∏ i, cis (angle (h i) (c i) (coordS c i) (x i) (t+U i)) := by
    unfold packet
    refine prod_congr rfl fun i _ => ?_
    rw [← mul_add]
    exact exact_phase (hc i).1 (hc i).2 (h1 i) (h2 i) (x i) (t+U i)
  rw [he,model,cis_sum]
  refine (norm_prod_sub_prod_le _ _ _ (fun _ _ => (norm_cis _).le)
    (fun _ _ => (norm_cis _).le)).trans (sum_le_sum fun i _ => ?_)
  refine (cis_lipschitz _ _).trans ?_
  rw [mul_assoc 2, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left
    (angle_error (hh i) (hc i).1 (hc i).2 (h1 i) (h2 i) hd (hr i) (x i) _) (by norm_num)

#check packet_model
#print axioms packet_model

open Module
open scoped InnerProductSpace

/-! ## A finite-dimensional covariance closure lemma

A family of coordinatewise contractions into a larger Hilbert space has a
fixed Gram matrix, even when the maps depend on the input coordinates and
are not rotation-equivariant. We align the old configurations by successive
reflections and minimize the distance of an aligned step. -/

section Gram

abbrev V (J : Type) := EuclideanSpace ℝ J

variable {J : Type} [Fintype J] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma align (a b : I → E) (h : ∀ i j, ⟪a i,a j⟫_ℝ = ⟪b i,b j⟫_ℝ) :
    ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i, T (a i) = b i := by
  classical
  suffices ∀ s : Finset I, ∃ T : E ≃ₗᵢ[ℝ] E, ∀ i ∈ s, T (a i) = b i by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ E,by simp⟩
  | insert i s _ ih =>
    obtain ⟨T,hT⟩ := ih
    let R := (ℝ ∙ (T (a i)-b i))ᗮ.reflection
    refine ⟨T.trans R, ?_⟩
    intro j hj
    change R (T (a j)) = b j
    rcases mem_insert.mp hj with rfl|hj
    · apply Submodule.reflection_sub
      rw [T.norm_map]
      have hh := h j j
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
    · rw [← hT j hj]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, T.inner_map_map,
        hT j hj, h, sub_self]

lemma compress (a : I → E) (h : Fintype.card I ≤ Fintype.card J) :
    ∃ b : I → V J, ∀ i j, ⟪b i,b j⟫_ℝ = ⟪a i,a j⟫_ℝ := by
  classical
  let S := Submodule.span ℝ (Set.range a)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
  have hd : finrank ℝ S ≤ Fintype.card J := (finrank_range_le_card a).trans h
  let e : Fin (finrank ℝ S) ↪ J := (Fin.castLEEmb hd).trans (Fintype.equivFin J).symm.toEmbedding
  let B := (stdOrthonormalBasis ℝ S).repr
  let v : I → S := fun i => ⟨a i, Submodule.subset_span (Set.mem_range_self i)⟩
  let z := fun i => (WithLp.toLp 2 (Function.extend e (B (v i)) (fun _ => 0)) : V J)
  refine ⟨z,fun i j => ?_⟩
  have he : ⟪B (v i),B (v j)⟫_ℝ = ⟪a i,a j⟫_ℝ := B.inner_map_map _ _
  rw [← he,PiLp.inner_apply,PiLp.inner_apply]
  symm
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro k hk
    simp [z,Function.extend_apply' _ _ _ hk]
  · intro k
    simp [z,Function.Injective.extend_apply e.injective]

lemma gram_coupling (a b : I → E) (y : I → V J)
    (hy : ∀ i j, ⟪y i,y j⟫_ℝ = ⟪a i,a j⟫_ℝ)
    (hd : Fintype.card (I ⊕ I) ≤ Fintype.card J) :
    ∃ z : I → V J, (∀ i j, ⟪z i,z j⟫_ℝ = ⟪b i,b j⟫_ℝ) ∧
      ∀ i, ‖z i - y i‖ = ‖b i - a i‖ := by
  obtain ⟨u,hu⟩ := compress (Sum.elim a b) hd
  obtain ⟨T,hT⟩ := align (fun i => u (Sum.inl i)) y (fun i j =>
    (hu _ _).trans (hy i j).symm)
  refine ⟨fun i => T (u (Sum.inr i)),fun i j => (T.inner_map_map _ _).trans (hu _ _),?_⟩
  intro i
  rw [← hT i,← T.map_sub,T.norm_map]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,hu,Sum.elim_inl,Sum.elim_inr]

omit [Fintype I] in
lemma gram_norm {u : I → V J} {v : I → E}
    (h : ∀ i j, ⟪u i,u j⟫_ℝ = ⟪v i,v j⟫_ℝ) (i : I) : ‖u i‖ = ‖v i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,h]

lemma gram_sum {u : I → V J} {v : I → E}
    (h : ∀ i j, ⟪u i,u j⟫_ℝ = ⟪v i,v j⟫_ℝ) (a : I → ℝ) :
    ‖∑ i, a i • u i‖ = ‖∑ i, a i • v i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [← real_inner_self_eq_norm_sq, sum_inner,inner_sum, real_inner_smul_left,
    real_inner_smul_right,h]

private def feasible (F : I → V J → E) : Set ((I → V J) × (I → V J)) :=
  {p | (∀ i, ‖p.1 i‖ ≤ 1) ∧ (∀ i, ‖p.2 i‖ ≤ 1) ∧
    ∀ i j, ⟪p.2 i,p.2 j⟫_ℝ = ⟪F i (p.1 i),F j (p.1 j)⟫_ℝ}

omit [Fintype I] in
private lemma compact_steps (F : I → V J → E) (hc : ∀ i, Continuous (F i)) :
    IsCompact (feasible F) := by
  let K : Set (I → V J) := {x | ∀ i, x i ∈ Metric.closedBall 0 1}
  have hK : IsCompact K := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine (hK.prod hK).of_isClosed_subset ?_ ?_
  · unfold feasible
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => ?_)
      (IsClosed.inter (isClosed_iInter fun i => ?_)
        (isClosed_iInter fun i => isClosed_iInter fun j => ?_))
    · exact isClosed_le ((continuous_apply i).comp continuous_fst).norm continuous_const
    · exact isClosed_le ((continuous_apply i).comp continuous_snd).norm continuous_const
    · exact isClosed_eq (((continuous_apply i).comp continuous_snd).inner
        ((continuous_apply j).comp continuous_snd))
        (((hc i).comp ((continuous_apply i).comp continuous_fst)).inner
          ((hc j).comp ((continuous_apply j).comp continuous_fst)))
  · rintro ⟨x,y⟩ ⟨hx,hy,_⟩
    exact ⟨fun i => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx i),
      fun i => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hy i)⟩

private lemma initial_step (F : I → V J → E) (hd : Fintype.card (I ⊕ I) ≤ Fintype.card J)
    (hb : ∀ i x, ‖x‖ ≤ 1 → ‖F i x‖ ≤ 1) : (feasible F).Nonempty := by
  obtain ⟨y,hy⟩ := compress (J := J) (fun i => F i 0)
    (le_trans (by simp : Fintype.card I ≤ Fintype.card (I ⊕ I)) hd)
  exact ⟨(0,y),fun i => by simp,fun i => (gram_norm hy i).trans_le (hb i 0 (by simp)),hy⟩

private lemma minimize_steps {A : Type} [NormedAddCommGroup A] {S : Set (A × A)}
    (hc : IsCompact S) (hne : S.Nonempty) :
    ∃ x y : A, (x,y) ∈ S ∧ ∀ u v : A, (u,v) ∈ S → ‖y-x‖ ≤ ‖v-u‖ := by
  obtain ⟨p,hp,hm⟩ := hc.exists_isMinOn hne
    (f := fun p => ‖p.2-p.1‖) (continuous_snd.sub continuous_fst).norm.continuousOn
  have h : ∀ q ∈ S, ‖p.2-p.1‖ ≤ ‖(q : A × A).2 - q.1‖ := Filter.eventually_principal.mp hm
  exact ⟨p.1,p.2,hp,fun u v => h (u,v)⟩

theorem gram_fixed_point (F : I → V J → E)
    (hd : Fintype.card (I ⊕ I) ≤ Fintype.card J)
    (hc : ∀ i, Continuous (F i))
    (hb : ∀ i x, ‖x‖ ≤ 1 → ‖F i x‖ ≤ 1)
    (hl : ∀ i x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F i y - F i x‖ ≤ ‖y-x‖/2) :
    ∃ v : I → V J, (∀ i, ‖v i‖ ≤ 1) ∧
      ∀ a : I → ℝ, ‖∑ i, a i • v i‖ = ‖∑ i, a i • F i (v i)‖ := by
  obtain ⟨x,y,hxy,hm⟩ := minimize_steps (compact_steps F hc) (initial_step F hd hb)
  change (∀ i, ‖x i‖ ≤ 1) ∧ (∀ i, ‖y i‖ ≤ 1) ∧
    ∀ i j, ⟪y i,y j⟫_ℝ = ⟪F i (x i),F j (x j)⟫_ℝ at hxy
  obtain ⟨hx',hy',hs⟩ := hxy
  obtain ⟨z,hz,hzy⟩ := gram_coupling (fun i => F i (x i)) (fun i => F i (y i)) y hs hd
  have hz' (i : I) : ‖z i‖ ≤ 1 := (gram_norm hz i).trans_le (hb i (y i) (hy' i))
  have hm' : ‖y-x‖ ≤ ‖z-y‖ := hm y z ⟨hy',hz',hz⟩
  have hz'' : ‖z-y‖ ≤ ‖y-x‖/2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply,hzy]
    exact (hl i _ _ (hx' i) (hy' i)).trans
      (div_le_div_of_nonneg_right (norm_le_pi_norm (y-x) i) (by norm_num))
  have he : ‖y-x‖ = 0 := by linarith only [hm',hz'',norm_nonneg (y-x)]
  have hyx : y = x := sub_eq_zero.mp (norm_eq_zero.mp he)
  subst y
  exact ⟨x,hx',fun a => gram_sum (u := x) (v := fun i => F i (x i)) hs a⟩

end Gram

#check gram_fixed_point
#print axioms gram_fixed_point

/-! ## Finite sign shifts and a discrete integration by parts estimate -/

section Signs
variable {K : Type} [Fintype K]

def form (a : K → ℝ) (x : Cube K) := ∑ j, bit j x * a j
def energy (a : K → ℝ) := ∑ j, a j ^ 2

lemma form_sq (a : K → ℝ) :
    unifAvg (fun x => form a x ^ 2) = energy a := by
  have h := weighted_variance (b := fun _ : K => 0) (fun _ => by norm_num) a
  simpa [weighted,prodDensity,coordS,form,energy] using h

lemma avg_prod_bound (f g : Cube K → ℝ) :
    unifAvg (fun x => f x * g x) ^ 2 ≤ unifAvg (fun x => f x ^ 2) * unifAvg (fun x => g x ^ 2) := by
  classical
  have hh := Finset.sum_mul_sq_le_sq_mul_sq univ f g
  unfold unifAvg
  simp only [smul_eq_mul,mul_pow]
  rw [mul_mul_mul_comm _ _ _ (∑ x, g x ^ 2),← sq]
  exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)

lemma avg_sq_le (f : Cube K → ℝ) : unifAvg f ^ 2 ≤ unifAvg (fun x => f x ^ 2) := by
  simpa only [mul_one,one_pow,unifAvg_const] using avg_prod_bound f (fun _ => 1)

lemma avg_norm_sq_le (f : Cube K → ℂ) :
    ‖unifAvg f‖ ^ 2 ≤ unifAvg (fun x => ‖f x‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_unifAvg_le f) 2).trans (avg_sq_le _)

lemma avg_complex_mul (a : ℂ) (f : Cube K → ℂ) :
    unifAvg (fun x => a * f x) = a * unifAvg f := by
  unfold unifAvg
  rw [← mul_sum,mul_smul_comm]

lemma avg_abs (f : Cube K → ℝ) : |unifAvg f| ≤ unifAvg (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using norm_unifAvg_le f

variable [DecidableEq K]

def turn (j : K) (x : Cube K) : Cube K := fun k => if k=j then !(x k) else x k

omit [Fintype K] in
lemma bit_turn (j : K) (x : Cube K) : bit j (turn j x) = -bit j x := by
  simp only [turn,bit,ite_true]
  cases x j <;> norm_num [sgn]

lemma avg_turn {E : Type} [AddCommMonoid E] [Module ℝ E] (j : K) (f : Cube K → E) :
    unifAvg (fun x => f (turn j x)) = unifAvg f := by
  have hinv : Function.Involutive (turn j) := by
    intro x; ext k; simp only [turn]; split <;> simp
  unfold unifAvg
  congr 1
  convert Fintype.sum_equiv hinv.toPerm (fun x => f (turn j x)) f (fun _ => rfl) using 2 <;>
    ext1 <;> simp

lemma form_turn (a : K → ℝ) (j : K) (x : Cube K) :
    form a (turn j x) = form a x - 2 * bit j x * a j := by
  unfold form
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ (fun k => bit k x*a k) (mem_univ j)]
  have he : ∑ k ∈ univ.erase j, bit k (turn j x)*a k =
      ∑ k ∈ univ.erase j, bit k x*a k :=
    sum_congr rfl fun k hk => by simp [turn,bit,(mem_erase.mp hk).1]
  rw [he,bit_turn]
  ring

lemma form_fourth (a : K → ℝ) :
    unifAvg (fun x => form a x ^ 4) ≤ 3*(energy a)^2 := by
  have h1 (j : K) : unifAvg (fun x => bit j x*a j*(form a x)^3) ≤
      3*a j^2*energy a := by
    let f := fun x => bit j x*a j*(form a x)^3
    let g := fun x => 3*a j^2*(form a x)^2
    have he (x : Cube K) : f x + f (turn j x) ≤ g x + g (turn j x) := by
      unfold f g
      rw [form_turn,bit_turn]
      unfold bit
      cases x j <;> norm_num [sgn] <;> nlinarith [sq_nonneg (a j ^ 2)]
    have hs := unifAvg_mono he
    rw [unifAvg_add,unifAvg_add,avg_turn,avg_turn] at hs
    have hg : unifAvg g = 3*a j^2*energy a := by
      unfold g; rw [unifAvg_mul_left,form_sq]
    change unifAvg f ≤ _
    linarith
  have h2 (x : Cube K) : form a x ^ 4 = ∑ j,bit j x*a j*(form a x)^3 := by
    rw [← sum_mul]
    change form a x ^ 4 = form a x * form a x ^ 3
    ring
  simp_rw [h2,unifAvg_sum]
  refine (sum_le_sum fun j _ => h1 j).trans_eq ?_
  rw [← sum_mul,← mul_sum,energy]
  ring

lemma form_cov (a : K → ℝ) (j : K) :
    unifAvg (fun x => bit j x * form a x) = a j := by
  let f := fun x => bit j x * form a x
  have he (x : Cube K) : f x + f (turn j x) = 2*a j := by
    unfold f
    rw [bit_turn,form_turn]
    unfold bit
    linear_combination 2*a j*sgn_sq (x j)
  have h1 : unifAvg (fun x => f x + f (turn j x)) = unifAvg (fun _ : Cube K => 2*a j) :=
    congrArg unifAvg (funext he)
  rw [unifAvg_add,avg_turn,unifAvg_const] at h1
  change unifAvg f = a j
  linarith

omit [DecidableEq K] in
lemma bessel_real (f : Cube K → ℝ) :
    ∑ j, (unifAvg (fun x => bit j x * f x))^2 ≤ unifAvg (fun x => (f x)^2) := by
  let a := fun j => unifAvg (fun x => bit j x * f x)
  have he (x : Cube K) : 2*(∑ j, a j * (bit j x*f x)) ≤ (form a x)^2+(f x)^2 := by
    have ht : ∑ j, a j * (bit j x*f x) = form a x*f x := by
      unfold form
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [ht]
    nlinarith [sq_nonneg (form a x - f x)]
  have h1 := unifAvg_mono he
  rw [unifAvg_mul_left,unifAvg_sum,unifAvg_add,form_sq] at h1
  have h2 : ∑ j, unifAvg (fun x => a j * (bit j x*f x)) = energy a := by
    refine sum_congr rfl fun j _ => ?_
    rw [unifAvg_mul_left,sq]
  rw [h2] at h1
  change energy a ≤ _
  linarith

def signed (f : Cube K → ℂ) (j : K) := unifAvg (fun x => (bit j x:ℂ)*f x)

omit [DecidableEq K] in
lemma signed_parts (f : Cube K → ℂ) (j : K) :
    (signed f j).re = unifAvg (fun x => bit j x * (f x).re) ∧
    (signed f j).im = unifAvg (fun x => bit j x * (f x).im) := by
  simp only [signed,unifAvg, Complex.smul_re,Complex.smul_im,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,and_self]

omit [DecidableEq K] in

lemma bessel (f : Cube K → ℂ) :
    ∑ j, ‖signed f j‖^2 ≤ unifAvg (fun x => ‖f x‖^2) := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,
    (signed_parts f _).1,(signed_parts f _).2,sum_add_distrib,unifAvg_add]
  exact add_le_add (bessel_real _) (bessel_real _)

lemma small_sine (t : ℝ) (ht : |t| ≤ 1/2) : |t| ≤ |Real.sin (2*t)| := by
  have h : |2*t| ≤ 1 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have he : |Real.sin (2*t) - 2*t| ≤ (1/2)*|2*t| := by
    let f := fun u => Real.sin u - u
    have hd (x : ℝ) : HasDerivAt f (Real.cos x-1) x := (Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)
    have hl (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) 1) : ‖deriv f x‖ ≤ 1/2 := by
      rw [(hd x).deriv,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
      nlinarith [one_sub_cos x,hx.1,hx.2]
    simpa [f] using (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => (hd x).differentiableAt) hl (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by norm_num)
      (show 2*t ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp h)
  have hx := abs_sub_abs_le_abs_sub (Real.sin (2*t)) (2*t)
  have hy := abs_sub_abs_le_abs_sub (2*t) (Real.sin (2*t))
  rw [abs_sub_comm] at hy
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he hy
  linarith

def disturbance (a : K → ℝ) (g : Cube K → ℂ) (x : Cube K) :=
  cis (form a x) * g x

lemma flip_ibp (a : K → ℝ) (g : Cube K → ℂ) (j : K) (ha : |a j| ≤ 1/2) :
    a j ^ 2 * ‖unifAvg (disturbance a g)‖ ^ 2 ≤
      8 * ‖signed (disturbance a g) j‖ ^ 2 +
      2 * unifAvg (fun x => ‖g (turn j x) - g x‖^2) := by
  let F := disturbance a g
  let G := fun x => (bit j x:ℂ)*F x
  let p : ℂ := Complex.I * (Real.sin (2*a j):ℂ)
  let q : ℂ := 1+(Real.cos (2*a j):ℂ)
  let err := fun x => (bit j x:ℂ)*cis (form a (turn j x)) * (g (turn j x) - g x)
  have he (x : Cube K) : p * F x = q * G x + err x + (G (turn j x) - G x) := by
    have hz : cis (form a (turn j x)) =
        cis (form a x)*((Real.cos (2*a j):ℂ) - (bit j x:ℂ)*p) := by
      rw [form_turn, sub_eq_add_neg, cis_add]
      congr 1
      have hcis (t : ℝ) : cis t = (Real.cos t : ℂ) + (Real.sin t : ℂ)*Complex.I := by
        rw [cis,mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
      unfold bit p
      cases x j <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,mul_neg,
        mul_one,neg_mul,neg_neg,hcis,Complex.ofReal_neg,Real.cos_neg,Real.sin_neg,
        Complex.ofReal_one] <;> ring
    unfold G err F disturbance
    rw [bit_turn,Complex.ofReal_neg,hz]
    have hsq : (bit j x:ℂ)^2 = 1 := by exact_mod_cast sgn_sq (x j)
    unfold q
    linear_combination - (p * cis (form a x) * g x) * hsq
  have h1 := congrArg unifAvg (funext he)
  rw [avg_complex_mul,unifAvg_add,unifAvg_add,avg_complex_mul,unifAvg_sub,avg_turn,
    sub_self,add_zero] at h1
  have hq : ‖q‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,Complex.norm_real,Real.norm_eq_abs]
    linarith [Real.abs_cos_le_one (2*a j)]
  have hp : |a j| ≤ ‖p‖ := by
    unfold p
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact small_sine _ ha
  have h2 : |a j| * ‖unifAvg F‖ ≤ 2*‖unifAvg G‖ + ‖unifAvg err‖ := by
    refine (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ?_
    rw [← norm_mul,h1]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have h3 := avg_norm_sq_le err
  have hn (x : Cube K) : ‖err x‖ = ‖g (turn j x) - g x‖ := by
    simp only [err,norm_mul,norm_cis,Complex.norm_real,Real.norm_eq_abs,bit,sign_abs,one_mul]
  simp_rw [hn] at h3
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow,sq_abs] at h4
  change a j^2 * ‖unifAvg F‖^2 ≤ 8 * ‖unifAvg G‖^2 + _
  nlinarith only [h4,h3,sq_nonneg (2*‖unifAvg G‖-‖unifAvg err‖)]

lemma discrete_ibp (a : K → ℝ) (g : Cube K → ℂ) (ha : ∀ j, |a j| ≤ 1/2) :
    energy a * ‖unifAvg (disturbance a g)‖^2 ≤
      8 * unifAvg (fun x => ‖g x‖^2) + 2 * ∑ j, unifAvg (fun x => ‖g (turn j x)-g x‖^2) := by
  have h1 := sum_le_sum (s := univ) fun j _ => flip_ibp a g j (ha j)
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at h1
  have h2 := bessel (disturbance a g)
  have he (x : Cube K) : ‖disturbance a g x‖ = ‖g x‖ := by
    rw [disturbance,norm_mul,norm_cis,one_mul]
  simp_rw [he] at h2
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) le_rfl)

end Signs

#check discrete_ibp
#print axioms discrete_ibp
#check form_fourth
#print axioms form_fourth

/-! ### The Hilbert-space encoding of a time interval -/
section Paths

variable {J : Type} [Fintype J]

def window (R : ℝ) : Measure ℝ := volume.restrict (Set.Ioc (-R) R)
abbrev PathSpace (J : Type) [Fintype J] (R : ℝ) :=
  WithLp 2 (V J × Lp (V J) 2 (window R))

lemma in_window {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) (R : ℝ) : MemLp f 2 (window R) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)

def traceVec (R : ℝ) (a : V J) (g : ℝ → V J) (hg : Continuous g) : PathSpace J R :=
  WithLp.toLp 2 (a, (in_window hg R).toLp g)

lemma trace_norm (R : ℝ) (a : V J) (g : ℝ → V J) (hg : Continuous g) :
    ‖traceVec R a g hg‖^2 = ‖a‖^2 + ∫ t, ‖g t‖^2 ∂window R := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖a‖^2 + ‖(in_window hg R).toLp g‖^2 = _
  rw [← real_inner_self_eq_norm_sq ((in_window hg R).toLp g),L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(in_window hg R).coeFn_toLp] with t ht
  rw [ht,real_inner_self_eq_norm_sq]

lemma trace_sub (R : ℝ) (a b : V J) (f g : ℝ → V J) (hf : Continuous f) (hg : Continuous g) :
    traceVec R a f hf - traceVec R b g hg = traceVec R (a-b) (f-g) (hf.sub hg) := by
  unfold traceVec
  rw [show (in_window (hf.sub hg) R).toLp (f-g) =
    (in_window hf R).toLp f - (in_window hg R).toLp g from (in_window hf R).toLp_sub _]
  rfl

lemma trace_sum (R : ℝ) (a : I → V J) (g : I → ℝ → V J)
    (hg : ∀ i, Continuous (g i)) (w : I → ℝ) :
    (∑ i, w i • traceVec R (a i) (g i) (hg i)) =
    traceVec R (∑ i, w i • a i) (fun t => ∑ i, w i • g i t)
      (continuous_finsetSum _ fun i _ => (hg i).const_smul (w i)) := by
  let z := fun i => (in_window (hg i) R).toLp (g i)
  let f := fun t => ∑ i, w i • g i t
  have hf : Continuous f := continuous_finsetSum _ fun i _ => (hg i).const_smul (w i)
  have h1 : (∑ i, w i • z i) = (in_window hf R).toLp f := by
    apply Lp.ext
    have h2 (i : I) : ∀ᵐ t ∂window R, (w i • z i : Lp (V J) 2 (window R)) t = w i • g i t := by
      filter_upwards [Lp.coeFn_smul (w i) (z i),(in_window (hg i) R).coeFn_toLp] with t ht ht'
      rw [ht,Pi.smul_apply,show z i t = g i t from ht']
    filter_upwards [Lp.coeFn_finsetSum univ (fun i => w i • z i),(in_window hf R).coeFn_toLp,
      ae_all_iff.mpr h2] with t ht ht' h2'
    rw [ht,ht',Finset.sum_apply]
    exact sum_congr rfl fun i _ => h2' i
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    rfl
  · rw [Prod.snd_sum]
    exact h1

lemma trace_upper {R C : ℝ} (hR : 0 < R) {a : V J} {g : ℝ → V J} (hg : Continuous g)
    (ha : ‖a‖^2 ≤ C) (hb : ∀ t, |t| ≤ R → ‖g t‖^2 ≤ C) :
    ‖traceVec R a g hg‖^2 ≤ (1+2*R)*C := by
  have ht : ∫ t, ‖g t‖^2 ∂window R ≤ ∫ _ : ℝ in Set.Ioc (-R) R, C := by
    refine integral_mono_ae ((hg.norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (integrableOn_const (by exact measure_Ioc_lt_top.ne)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hb t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (by linarith),smul_eq_mul] at ht
  rw [trace_norm]
  linarith

lemma trace_scalar {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R) {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    f t ^ 2 ≤ 2*f (-R)^2 + 4*R*(∫ x, (g x)^2 ∂window R) := by
  obtain ⟨ht1,ht2⟩ := abs_le.mp ht
  have he (u : ℝ) (hu : -R ≤ u) : ∫ x in Set.Ioc (-R) u, g x = f u - f (-R) := by
    rw [← intervalIntegral.integral_of_le hu]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x) (hg.intervalIntegrable _ _)
  let b := (f t - f (-R))/(2*R)
  have hi : IntegrableOn (fun x => g x ^ 2) (Set.Ioc (-R) R) :=
    (hg.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : (∫ x in Set.Ioc (-R) t, 2*b*g x - b^2) ≤ ∫ x in Set.Ioc (-R) t, (g x)^2 :=
    integral_mono (((hg.const_mul _).sub continuous_const).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (hi.mono_set (Set.Ioc_subset_Ioc le_rfl ht2))
      (fun x => by nlinarith [sq_nonneg (g x - b)])
  have hs' := hs.trans (setIntegral_mono_set hi (ae_of_all _ fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc le_rfl ht2)))
  rw [integral_sub ((hg.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (integrableOn_const (by exact measure_Ioc_lt_top.ne)),integral_const_mul,he t ht1,
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (by linarith),smul_eq_mul] at hs'
  have hb : 2*b*(f t - f (-R)) - (t - -R)*b^2 ≥ (f t - f (-R))^2/(2*R) := by
    unfold b
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg (f t - f (-R)))]
  have hq := (div_le_iff₀ (by positivity : 0 < 2*R)).mp (hb.trans hs')
  unfold window
  nlinarith [sq_nonneg (f t - 2*f (-R))]

lemma trace_eval {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R) {f g : ℝ → V J}
    (hf : ∀ j x, HasDerivAt (fun y => f y j) (g x j) x) (hg : Continuous g) :
    ‖f t‖^2 ≤ (2+4*R)*‖traceVec R (f (-R)) g hg‖^2 := by
  have hg' (j : J) : Continuous fun x => g x j := (PiLp.continuous_apply _ _ j).comp hg
  have he : ‖f t‖^2 ≤ 2*‖f (-R)‖^2 + 4*R*(∫ x, ‖g x‖^2 ∂window R) := by
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
    have hi (j : J) (_ : j ∈ univ) : Integrable (fun x => g x j ^ 2) (window R) :=
      (((hg' j).pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    rw [integral_finsetSum univ hi,
      mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun j _ => trace_scalar hR ht (hf j) (hg' j)
  rw [trace_norm]
  nlinarith [integral_nonneg (μ := window R) (fun x => sq_nonneg ‖g x‖),
    mul_nonneg hR.le (sq_nonneg ‖f (-R)‖)]

end Paths
section Profile
variable {K : Type} [Fintype K] [DecidableEq K]

abbrev Coordinates (K : Type) := Cube K × Option K

def profile (f : Cube K → ℝ) : V (Coordinates K) :=
  WithLp.toLp 2 fun p => (Real.sqrt (Fintype.card (Cube K) : ℝ))⁻¹ *
    match p.2 with
    | none => f p.1
    | some j => f (turn j p.1) - f p.1

lemma profile_norm (f : Cube K → ℝ) :
    ‖profile f‖^2 = unifAvg (fun x => f x ^ 2) +
      ∑ j, unifAvg (fun x => (f (turn j x) - f x)^2) := by
  have ht : ∀ g : Cube K → ℝ, unifAvg g = (Fintype.card (Cube K) : ℝ)⁻¹ * ∑ x, g x := by
    intro g
    unfold unifAvg
    rw [smul_eq_mul]
    congr 1
    · congr 3
      exact Subsingleton.elim _ _
    · congr 1
      ext1
      simp
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  simp only [profile,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,mul_pow,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Fintype.sum_option,ht,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset (Cube K))) (t := (univ : Finset K))]
  simp only [mul_sum]

lemma profile_sub (f g : Cube K → ℝ) :
    profile f - profile g = profile (fun x => f x - g x) := by
  ext ⟨x,j⟩
  cases j <;> simp [profile] <;> ring

lemma profile_sum (w : I → ℝ) (f : I → Cube K → ℝ) :
    (∑ i, w i • profile (f i)) = profile (fun x => ∑ i, w i*f i x) := by
  ext ⟨x,j⟩
  cases j <;> simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,Pi.smul_apply,
    smul_eq_mul,profile,WithLp.ofLp_toLp,← sum_sub_distrib,mul_sum] <;>
    exact sum_congr rfl fun _ _ => by ring

lemma profile_continuous {f : ℝ → Cube K → ℝ} (hc : ∀ x, Continuous fun t => f t x) :
    Continuous (fun t => profile (f t)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  cases p with
  | mk x j =>
    cases j
    · exact continuous_const.mul (hc x)
    · next j => exact continuous_const.mul ((hc (turn j x)).sub (hc x))

lemma profile_deriv {f g : ℝ → Cube K → ℝ} {t : ℝ}
    (hd : ∀ x, HasDerivAt (fun v => f v x) (g t x) t) (j : Coordinates K) :
    HasDerivAt (fun v => profile (f v) j) (profile (g t) j) t := by
  rcases j with ⟨x,j⟩
  cases j
  · exact (hd x).const_mul _
  · next j => exact ((hd (turn j x)).sub (hd x)).const_mul _

lemma profile_const (v : ℝ) : ‖profile (fun _ : Cube K => v)‖^2 = v^2 := by
  simp [profile_norm,unifAvg_const]

lemma phase_cancellation (a : K → ℝ) (f : Cube K → ℝ) (ha : ∀ j, |a j| ≤ 1/2)
    {η : ℝ} (hη : 0 < η) (he : 32 * ‖profile f‖^2 ≤ η^2 * energy a) :
    ‖unifAvg (fun x => cis (form a x) * (cis (f x) - 1))‖ ≤ η := by
  let g := fun x => cis (f x) - 1
  have hn (x : Cube K) : ‖g x‖^2 ≤ 4*(f x)^2 := by
    have ht := cis_lipschitz (f x) 0
    rw [cis_zero, sub_zero] at ht
    simpa only [mul_pow, sq_abs,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hn' (j : K) (x : Cube K) : ‖g (turn j x) - g x‖^2 ≤ 4*(f (turn j x)-f x)^2 := by
    unfold g
    rw [sub_sub_sub_cancel_right]
    simpa only [mul_pow,sq_abs,show (2:ℝ)^2=4 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg _) (cis_lipschitz (f (turn j x)) (f x)) 2
  have h1 := unifAvg_mono hn
  rw [unifAvg_mul_left] at h1
  have h2 := sum_le_sum (s := univ) fun j _ => unifAvg_mono (hn' j)
  simp_rw [unifAvg_mul_left,← mul_sum] at h2
  have h3 : 0 ≤ ∑ j, unifAvg (fun x => (f (turn j x)-f x)^2) :=
    sum_nonneg fun _ _ => unifAvg_nonneg fun _ => sq_nonneg _
  rw [profile_norm] at he
  change ‖unifAvg (disturbance a g)‖ ≤ η
  apply le_of_sq_le_sq _ hη.le
  have ha' : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _
  rcases ha'.eq_or_lt with h|h
  · have h4 := avg_norm_sq_le (disturbance a g)
    have ht (x : Cube K) : ‖disturbance a g x‖ = ‖g x‖ := by simp [disturbance,norm_cis]
    simp_rw [ht] at h4
    rw [← h, mul_zero] at he
    linarith [sq_nonneg η]
  apply le_of_mul_le_mul_left _ h
  linarith only [he,discrete_ibp a g ha,h1,h2,h3]

end Profile

#check phase_cancellation
#print axioms phase_cancellation

/-! ### Global derivative estimates for the common speed -/

def accel (h c u : ℝ) :=
  -(1-c)*h*Real.sin (h*u) / (1-c*Real.cos (h*u))^2

lemma speed_deriv (h : ℝ) {c : ℝ} (hc : |c| < 1) (u : ℝ) :
    HasDerivAt (speed h c) (accel h c u) u := by
  have hp := denom_pos hc (h*u)
  have ht : HasDerivAt (fun t => Real.cos (h*t)) (-Real.sin (h*u)*h) u := by
    simpa using ((hasDerivAt_id' u).const_mul h).cos
  convert (((ht.const_sub 1).neg).div ((ht.const_mul c).const_sub 1) hp.ne') using 1
  · rfl
  unfold accel
  congr 1
  simp only [Pi.neg_apply]
  ring

lemma accel_deriv (h : ℝ) {c : ℝ} (hc : |c| < 1) (u : ℝ) :
    HasDerivAt (accel h c)
      (-(1-c)*h^2 * (Real.cos (h*u)*(1-c*Real.cos (h*u))-2*c*Real.sin (h*u)^2) /
        (1-c*Real.cos (h*u))^3) u := by
  have hp := denom_pos hc (h*u)
  have ht : HasDerivAt (fun t => h*t) h u := by simpa using (hasDerivAt_id' u).const_mul h
  convert ((ht.sin.const_mul (-(1-c)*h)).div
    ((((ht.cos.const_mul c).const_sub 1)).pow 2) (pow_ne_zero 2 hp.ne')) using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma sin_denom {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) (x : ℝ) :
    Real.sin x ^ 2 ≤ 2 * (1-c*Real.cos x) := by
  nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (c-Real.cos x)]

lemma accel_bound {h c s δ : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hc' : c < 1)
    (hsq : s^2 = 1-c^2) (hd : 0 < δ) (hr : h ≤ δ*s) (u : ℝ) :
    |accel h c u| ≤ 2*δ := by
  let D := 1-c*Real.cos (h*u)
  have hD : 1-c ≤ D := by unfold D; nlinarith [mul_le_of_le_one_right hc (Real.cos_le_one (h*u))]
  have hD' : 0 < D := lt_of_lt_of_le (sub_pos.mpr hc') hD
  have hs' : s^2 ≤ 2*D := by nlinarith [sq_nonneg (1-c)]
  have hs'' : h^2 ≤ 2*δ^2*D := by
    nlinarith [pow_le_pow_left₀ hh.le hr 2,mul_le_mul_of_nonneg_left hs' (sq_nonneg δ)]
  have hsin : (Real.sin (h*u))^2 ≤ 2*D := sin_denom hc hc' _
  have h1 : h * |Real.sin (h*u)| ≤ 2*δ*D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs]
    exact (mul_le_mul hs'' hsin (sq_nonneg _) (by positivity)).trans_eq (by ring)
  rw [accel,abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hc'.le),
    abs_of_pos hh,abs_of_nonneg (sq_nonneg D),div_le_iff₀ (pow_pos hD' 2),mul_assoc]
  exact (mul_le_mul hD h1 (by positivity) hD'.le).trans_eq (by ring)

lemma accel_rate {h c s δ : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hc' : c < 1)
    (hsq : s^2 = 1-c^2) (hd : 0 < δ) (hr : h ≤ δ*s) (u : ℝ) :
    ‖deriv (accel h c) u‖ ≤ 10*δ^2 := by
  let D := 1-c*Real.cos (h*u)
  have hD : 1-c ≤ D := by unfold D; nlinarith [mul_le_of_le_one_right hc (Real.cos_le_one (h*u))]
  have hD' : 0 < D := lt_of_lt_of_le (sub_pos.mpr hc') hD
  have hs' : s^2 ≤ 2*D := by nlinarith [sq_nonneg (1-c)]
  have hs'' : h^2 ≤ 2*δ^2*D := by
    nlinarith [pow_le_pow_left₀ hh.le hr 2,mul_le_mul_of_nonneg_left hs' (sq_nonneg δ)]
  have hsin : (Real.sin (h*u))^2 ≤ 2*D := sin_denom hc hc' _
  have h1 : |Real.cos (h*u)*D-2*c*Real.sin (h*u)^2| ≤ 5*D := by
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right (Real.cos_le_one (h*u)) hD'.le,
      mul_le_mul_of_nonneg_right (Real.neg_one_le_cos (h*u)) hD'.le,
      mul_nonneg hc (sq_nonneg (Real.sin (h*u))),
      mul_le_mul_of_nonneg_right hc'.le (sq_nonneg (Real.sin (h*u)))]
  rw [(accel_deriv h (show |c| < 1 by rwa [abs_of_nonneg hc]) _).deriv,
    Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sub_nonneg.mpr hc'.le),
    abs_of_nonneg (sq_nonneg _),abs_of_pos (pow_pos hD' 3),div_le_iff₀ (pow_pos hD' 3)]
  exact (mul_le_mul (mul_le_mul hD hs'' (sq_nonneg _) hD'.le) h1 (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

def Slow (B : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ x, HasDerivAt f (d x) x) ∧ |d 0| ≤ B ∧
    (∀ x y, |d y-d x| ≤ B*|y-x|) ∧ f 0 = 0

lemma lipschitz_deriv {f d : ℝ → ℝ} {B : ℝ}
    (hd : ∀ x, HasDerivAt f (d x) x) (hb : ∀ x, ‖deriv f x‖ ≤ B) (x y : ℝ) :
    |f y-f x| ≤ B*|y-x| := by
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    |>.norm_image_sub_le_of_norm_deriv_le (fun u _ => (hd u).differentiableAt) (fun u _ => hb u)
    (Set.mem_univ x) (Set.mem_univ y)

lemma both_slow {h c s δ : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (hc' : c < 1)
    (hsq : s^2 = 1-c^2) (hd : 0 < δ) (hd' : δ ≤ 1) (hr : h ≤ δ*s) :
    Slow (10*δ) (bend h c) ∧ Slow (10*δ) (speed h c) := by
  have h1 : |c| < 1 := by rwa [abs_of_nonneg hc]
  have hs0 : speed h c 0 = 0 := by simp [speed]
  constructor
  · refine ⟨speed h c,bend_deriv h h1,by rw [hs0,abs_zero]; positivity,
      lipschitz_deriv (speed_deriv h h1) ?_,bend_zero _ _⟩
    intro u
    rw [(speed_deriv h h1 u).deriv,Real.norm_eq_abs]
    exact (accel_bound hh hc hc' hsq hd hr _).trans (by linarith)
  · refine ⟨accel h c,speed_deriv h h1,(accel_bound hh hc hc' hsq hd hr _).trans (by linarith),
      lipschitz_deriv (accel_deriv h h1) ?_,hs0⟩
    intro u
    exact (accel_rate hh hc hc' hsq hd hr _).trans (by nlinarith)

lemma Slow.diff {B : ℝ} {f : ℝ → ℝ} (hf : Slow B f) (hb : 0 ≤ B) (x y : ℝ) :
    |f y-f x| ≤ B*(1+|x|+|y|)*|y-x| := by
  obtain ⟨d,hd,h0,hl,_⟩ := hf
  have hu (t : ℝ) (ht : t ∈ Set.uIcc x y) : ‖deriv f t‖ ≤ B*(1+|x|+|y|) := by
    have ht' : |t| ≤ |x|+|y| := by
      apply abs_le.mpr
      rcases Set.mem_uIcc.mp ht with ht|ht <;> constructor <;>
        linarith [le_abs_self x,neg_le_abs x,le_abs_self y,neg_le_abs y]
    rw [(hd t).deriv,Real.norm_eq_abs]
    have h1 := hl 0 t
    rw [sub_zero] at h1
    linarith [abs_sub_abs_le_abs_sub (d t) (d 0),mul_le_mul_of_nonneg_left ht' hb]
  simpa only [Real.norm_eq_abs] using (convex_uIcc x y).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) hu Set.left_mem_uIcc Set.right_mem_uIcc

lemma Slow.mixed {B : ℝ} {f : ℝ → ℝ} (hf : Slow B f) (x y h : ℝ) :
    |(f (y+h)-f y) - (f (x+h)-f x)| ≤ B*|h| * |y-x| := by
  obtain ⟨d,hd,_,hl,_⟩ := hf
  let g := fun t => f (t+h)-f t
  have hg (t : ℝ) : HasDerivAt g (d (t+h)-d t) t := by
    have h1 : HasDerivAt (fun u => f (u+h)) (d (t+h)) t := by
      simpa only [Function.comp_def,mul_one] using (hd (t+h)).comp t ((hasDerivAt_id' t).add_const h)
    exact h1.sub (hd t)
  refine lipschitz_deriv hg (fun t => ?_) x y
  rw [(hg t).deriv,Real.norm_eq_abs]
  simpa only [add_sub_cancel_left] using hl t (t+h)

#check both_slow
#print axioms both_slow

section ProfileEstimates
variable {K : Type} [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
lemma energy_nonneg (a : K → ℝ) : 0 ≤ energy a := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq K] in
lemma form_sub (a b : K → ℝ) (x : Cube K) : form (a-b) x = form a x-form b x := by
  simp only [form,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [DecidableEq K] in
lemma small_coordinate {a : K → ℝ} (ha : energy a ≤ 2) (j : K) : |a j| ≤ 2 := by
  have hle : a j^2 ≤ energy a := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
  nlinarith [sq_abs (a j)]

lemma form_cross {a : K → ℝ} (ha : energy a ≤ 2) (d : K → ℝ) :
    unifAvg (fun x => (form a x)^2*(form d x)^2) ≤ 6 * energy d := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (energy_nonneg d))
  have h1 := avg_prod_bound (fun x => (form a x)^2) (fun x => (form d x)^2)
  simp only [← pow_mul, show 2*2=4 from rfl] at h1
  have h2 : unifAvg (fun x => form a x^4) ≤ 12 :=
    (form_fourth a).trans (by nlinarith [energy_nonneg a])
  exact h1.trans ((mul_le_mul h2 (form_fourth d) (unifAvg_nonneg fun _ => by positivity)
    (by norm_num)).trans_eq (by ring))

def cap (R : ℝ) := 10+2*R
def loss (R : ℝ) := 1000 * (1 + cap R ^ 2)

lemma Slow.base {B : ℝ} {f : ℝ → ℝ} (hf : Slow B f) (hb : 0 ≤ B)
    {t R : ℝ} (ht : |t| ≤ R) {a b : K → ℝ} (ha : energy a ≤ 2) (hbb : energy b ≤ 2) :
    unifAvg (fun x => (f (t+form b x)-f (t+form a x))^2) ≤
      B^2 * (3*cap R ^ 2 + 36) * energy (b-a) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans ht
  have he (x : Cube K) :
      (f (t+form b x)-f (t+form a x))^2 ≤ B^2 *
        (3*cap R^2 * (form (b-a) x)^2 + 3*(form a x^2*form (b-a) x^2) +
        3*(form b x^2*form (b-a) x^2)) := by
    have hh := hf.diff hb (t+form a x) (t+form b x)
    rw [add_sub_add_left_eq_sub,← form_sub] at hh
    have h1 : (1+|t+form a x|+|t+form b x|)^2 ≤
        3*cap R^2 + 3*(form a x)^2+3*(form b x)^2 := by
      have hcap : 1+|t+form a x|+|t+form b x| ≤ cap R+|form a x|+|form b x| := by
        unfold cap
        linarith [abs_add_le t (form a x), abs_add_le t (form b x)]
      refine (pow_le_pow_left₀ (by positivity) hcap 2).trans ?_
      nlinarith [sq_nonneg (cap R-|form a x|),sq_nonneg (cap R-|form b x|),
        sq_nonneg (|form a x|-|form b x|),sq_abs (form a x),sq_abs (form b x)]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs,mul_pow,mul_pow,sq_abs] at h2
    exact h2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (sq_nonneg B))
      (sq_nonneg _)).trans_eq (by ring))
  refine (unifAvg_mono he).trans ?_
  simp only [unifAvg_mul_left,unifAvg_add,form_sq]
  rw [mul_assoc (B^2)]
  exact mul_le_mul_of_nonneg_left (by linarith [form_cross ha (b-a),form_cross hbb (b-a)]) (sq_nonneg _)

lemma Slow.flip_point {B : ℝ} {f : ℝ → ℝ} (hf : Slow B f) (hb : 0 ≤ B)
    {t R : ℝ} (ht : |t| ≤ R) {a b : K → ℝ} (ha : energy a ≤ 2) (hbb : energy b ≤ 2)
    (j : K) (x : Cube K) :
    ((f (t+form b (turn j x))-f (t+form a (turn j x))) -
      (f (t+form b x)-f (t+form a x)))^2 ≤ B^2 *
      (8*((b-a) j)^2 * (2*cap R^2 + 8*form b x^2) + 8*(a j)^2 * form (b-a) x ^ 2) := by
  let u := t+form a x
  let v := t+form b x
  let p := -(2*bit j x*a j)
  let q := -(2*bit j x*b j)
  have h1 (c : ℝ) : |-(2*bit j x*c)| = 2*|c| := by
    rw [abs_neg,abs_mul,abs_mul,bit,sign_abs,abs_of_pos (by norm_num : (0:ℝ)<2),mul_one]
  have hp : |p| = 2*|a j| := h1 _
  have hq : |q| = 2*|b j| := h1 _
  have hdiff : |q-p| = 2*|(b-a) j| := by
    rw [show q-p = -(2*bit j x*((b-a) j)) by unfold p q; rw [Pi.sub_apply]; ring,h1]
  have h2 := hf.diff hb (v+p) (v+q)
  rw [add_sub_add_left_eq_sub,hdiff] at h2
  have h3 := hf.mixed u v p
  rw [hp,show v-u = form (b-a) x by rw [form_sub]; unfold v u; ring] at h3
  have h4 : (1+|v+p|+|v+q|)^2 ≤ 2*cap R^2 + 8*form b x^2 := by
    refine (pow_le_pow_left₀ (by positivity) (show 1+|v+p|+|v+q| ≤ cap R+2*|form b x| by
      have hv : |v| ≤ R+|form b x| := (abs_add_le _ _).trans (add_le_add ht le_rfl)
      unfold cap
      linarith [abs_add_le v p,abs_add_le v q,small_coordinate ha j,small_coordinate hbb j]) 2).trans ?_
    nlinarith [sq_nonneg (cap R-2*|form b x|),sq_abs (form b x)]
  rw [form_turn,form_turn,show t+(form b x-2*bit j x*b j) = v+q by unfold v q; ring,
    show t+(form a x-2*bit j x*a j) = u+p by unfold u p; ring]
  change ((f (v+q)-f (u+p))-(f v-f u))^2 ≤ _
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  simp only [sq_abs,mul_pow] at h5 h6
  have h7 : (f (v+q)-f (v+p))^2 ≤ B^2*(2*cap R^2+8*form b x^2)*(2^2*((b-a) j)^2) :=
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (by positivity))
  nlinarith only [h7,h6,sq_nonneg ((f (v+q)-f (v+p))-((f (v+p)-f v)-(f (u+p)-f u)))]

lemma Slow.profile_diff {B : ℝ} {f : ℝ → ℝ} (hf : Slow B f) (hb : 0 ≤ B)
    {t R : ℝ} (ht : |t| ≤ R) {a b : K → ℝ} (ha : energy a ≤ 2) (hbb : energy b ≤ 2) :
    ‖profile (fun x => f (t+form b x)) - profile (fun x => f (t+form a x))‖^2 ≤
      B^2 * loss R * energy (b-a) := by
  rw [profile_sub,profile_norm]
  have h1 := sum_le_sum (s := univ) fun j _ =>
    unifAvg_mono (hf.flip_point hb ht ha hbb j)
  simp only [unifAvg_mul_left,unifAvg_add,unifAvg_const,form_sq,← mul_sum,sum_add_distrib,
    ← sum_mul] at h1
  refine (add_le_add (hf.base hb ht ha hbb) h1).trans ?_
  change B^2 * (3*cap R^2+36)*energy (b-a) +
    B^2 * (8*energy (b-a)*(2*cap R^2+8*energy b) + 8*energy a*energy (b-a)) ≤ _
  have he : 3*cap R^2+36+8*(2*cap R^2+8*energy b)+8*energy a ≤ loss R := by
    unfold loss
    linarith [sq_nonneg (cap R)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (sq_nonneg B))
    (energy_nonneg (b-a))]

end ProfileEstimates

#check Slow.profile_diff
#print axioms Slow.profile_diff

section Closure
variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq K]

lemma gram_unit {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : I → V J → E) (hd : Fintype.card (I ⊕ I) ≤ Fintype.card J)
    {q : ℝ} (hq : q ≤ 1) (hb : ∀ i x, ‖x‖ ≤ 1 → ‖F i x‖ ≤ q)
    (hl : ∀ i x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F i y - F i x‖ ≤ ‖y-x‖/2) :
    ∃ v : I → V J, (∀ i, ‖v i‖ ≤ q) ∧
      ∀ a : I → ℝ, ‖∑ i, a i • v i‖ = ‖∑ i, a i • F i (v i)‖ := by
  classical
  let p := fun x : V J => (max 1 ‖x‖)⁻¹ • x
  have hp (x : V J) : ‖p x‖ ≤ 1 := by
    unfold p
    have hp' : 0 < max 1 ‖x‖ := by positivity
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp'),← div_eq_inv_mul,div_le_one hp']
    exact le_max_right _ _
  have hi (x : V J) (hx : ‖x‖ ≤ 1) : p x = x := by
    simp [p,max_eq_left hx]
  have hc (i : I) : Continuous (fun x => F i (p x)) := by
    have hp' : Continuous p := ((continuous_const.max continuous_norm).inv₀
      (fun x => ne_of_gt (by positivity))).smul continuous_id'
    rw [Metric.continuous_iff]
    intro x ε he
    obtain ⟨δ,hδ,hs⟩ := Metric.continuous_iff.mp hp' x ε he
    refine ⟨δ,hδ,fun y hy => ?_⟩
    rw [dist_eq_norm]
    have hd' := hs y hy
    rw [dist_eq_norm] at hd'
    exact (hl i _ _ (hp x) (hp y)).trans_lt (by linarith)
  obtain ⟨v,hv,he⟩ := gram_fixed_point (fun i x => F i (p x)) hd hc
    (fun i x _ => (hb i _ (hp x)).trans hq) (by
      intro i x y hx hy
      rw [hi x hx,hi y hy]
      exact hl i x y hx hy)
  have hev : ∀ i, p (v i) = v i := fun i => hi _ (hv i)
  simp_rw [hev] at he
  refine ⟨v,fun i => ?_,he⟩
  have hi' := he (fun j => if i = j then 1 else 0)
  simp only [ite_smul,one_smul,zero_smul,sum_ite_eq,mem_univ,ite_true] at hi'
  exact hi'.trans_le (hb i _ (hv i))

/-- The sign profile and its time derivative are treated as one vector.
This encodes all real `t` in the interval with the same covariance. -/
def curve (a : K → ℝ) (f : ℝ → ℝ) (t : ℝ) : V (Coordinates K) :=
  profile fun x => f (t + form a x)

lemma curve_cont (a : K → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (curve a f) :=
  profile_continuous (f := fun t x => f (t+form a x))
    (fun _ => hf.comp (continuous_id'.add continuous_const))

lemma curve_deriv (a : K → ℝ) {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (j : Coordinates K) (t : ℝ) :
    HasDerivAt (fun v => curve a f v j) (curve a g t j) t := by
  refine profile_deriv (f := fun v x => f (v+form a x)) (g := fun v x => g (v+form a x)) ?_ j
  intro x
  simpa only [Function.comp_def,mul_one] using
    (hf (t+form a x)).comp t ((hasDerivAt_id' t).add_const (form a x))

lemma Slow.zero_bound {B R t : ℝ} {f : ℝ → ℝ} (hf : Slow B f) (hb : 0 ≤ B)
    (ht : |t| ≤ R) :
    ‖curve (0 : K → ℝ) f t‖^2 ≤ B^2 * ((1+R)*R)^2 := by
  have hR := (abs_nonneg t).trans ht
  have h1 := hf.diff hb 0 t
  rw [hf.choose_spec.2.2.2,sub_zero,abs_zero,add_zero,sub_zero] at h1
  have h2 : |f t| ≤ B*((1+R)*R) := h1.trans (by rw [← mul_assoc]; gcongr)
  simp only [curve,form,Pi.zero_apply,mul_zero,sum_const_zero,add_zero,profile_const]
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) h2 2

def recordVec (R : ℝ) (a : K → ℝ) (f g : ℝ → ℝ) (hg : Continuous g) :
    PathSpace (Coordinates K) R :=
  traceVec R (curve a f (-R)) (curve a g) (curve_cont _ hg)

lemma record_diff {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) {a b : K → ℝ}
    (ha : energy a ≤ 2) (hb : energy b ≤ 2)
    {f g : ℝ → ℝ} (hg : Continuous g) (hf1 : Slow B f) (hg1 : Slow B g) :
    ‖recordVec R b f g hg - recordVec R a f g hg‖^2 ≤
      (1+2*R)*(B^2*loss R*energy (b-a)) := by
  unfold recordVec
  rw [trace_sub]
  exact trace_upper hR _ (hf1.profile_diff hB (by rw [abs_neg,abs_of_pos hR]) ha hb)
    (fun _ ht => hg1.profile_diff hB ht ha hb)

lemma record_zero {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B)
    {f g : ℝ → ℝ} (hg : Continuous g) (hf1 : Slow B f) (hg1 : Slow B g) :
    ‖recordVec R (0 : K → ℝ) f g hg‖^2 ≤
      (1+2*R)*(B^2*((1+R)*R)^2) :=
  trace_upper hR _ (hf1.zero_bound hB (by rw [abs_neg,abs_of_pos hR]))
    (fun _ ht => hg1.zero_bound hB ht)

lemma record_sum (R : ℝ) (a : I → K → ℝ) (f g : I → ℝ → ℝ)
    (hg : ∀ i, Continuous (g i)) (hd : ∀ i t, HasDerivAt (f i) (g i t) t) (w : I → ℝ)
    (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) :
    ‖profile (fun x => ∑ i, w i * f i (t+form (a i) x))‖^2 ≤
      (2+4*R) * ‖∑ i, w i • recordVec R (a i) (f i) (g i) (hg i)‖^2 := by
  unfold recordVec
  rw [trace_sum R (fun i => curve (a i) (f i) (-R)) (fun i => curve (a i) (g i))
    (fun i => curve_cont (a i) (hg i)),← profile_sum w (fun i x => f i (t+form (a i) x))]
  let F := fun u => ∑ i, w i • curve (a i) (f i) u
  let G := fun u => ∑ i, w i • curve (a i) (g i) u
  have hc : Continuous G := continuous_finsetSum _ fun i _ =>
    (curve_cont (a i) (hg i)).const_smul (w i)
  refine trace_eval (f := F) (g := G) hR ht ?_ hc
  intro j u
  simp only [F,G,WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (curve_deriv (a i) (hd i) j u).const_mul _

end Closure

#check record_sum
#print axioms record_sum
#check gram_unit
#print axioms gram_unit

/-! ### Spreading a shift over finitely many small sign increments -/

section Spread
variable {J : Type} [Fintype J] {m : ℕ}

abbrev Copies (J : Type) (m : ℕ) := J × Fin m
abbrev Pair (J : Type) (m : ℕ) := Copies J m ⊕ Copies J m

def copy (m : ℕ) (v : V J) (p : Copies J m) : ℝ := v p.1 / Real.sqrt m
def spread (m : ℕ) (v : V J) : Pair J m → ℝ := Sum.elim (copy m v) (fun j => -copy m v j)

lemma copy_energy (hm : 0 < m) (v : V J) : energy (copy m v) = ‖v‖^2 := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [energy,Fintype.sum_prod_type,EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun j _ => ?_
  simp only [copy,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Real.norm_eq_abs,sq_abs]
  field_simp

lemma spread_energy (hm : 0 < m) (v : V J) : energy (spread m v) = 2*‖v‖^2 := by
  rw [energy,Fintype.sum_sum_type]
  simp only [spread,Sum.elim_inl,Sum.elim_inr,neg_sq]
  rw [← two_mul,← energy,copy_energy hm]

omit [Fintype J] in
lemma spread_sub (m : ℕ) (v w : V J) :
    spread m v - spread m w = spread m (v-w) := by
  ext j
  cases j <;> simp [spread,copy,sub_div]
  ring

lemma spread_sum (m : ℕ) (v : I → V J) (w : I → ℝ) (x : Cube (Pair J m)) :
    form (spread m (∑ i, w i • v i)) x = ∑ i, w i * form (spread m (v i)) x := by
  simp only [form,mul_sum]
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun j _ => ?_
  cases j <;> simp only [spread,Sum.elim_inl,Sum.elim_inr,copy,WithLp.ofLp_sum,Finset.sum_apply,
    WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul,Finset.sum_div,← sum_neg_distrib,mul_sum] <;>
    exact sum_congr rfl fun _ _ => by ring

lemma form_spread (m : ℕ) (v : V J) (x : Cube (Pair J m)) :
    form (spread m v) x = form (copy m v) (x ∘ Sum.inl) - form (copy m v) (x ∘ Sum.inr) := by
  rw [form,Fintype.sum_sum_type]
  simp only [spread,Sum.elim_inl,Sum.elim_inr,mul_neg,sum_neg_distrib,form,bit,
    Function.comp_apply,sub_eq_add_neg]

lemma spread_small {M : ℝ} (hM : 2*M < Real.sqrt m) (hm : 0 < m)
    (v : V J) (hv : ‖v‖ ≤ M) (j : Pair J m) : |spread m v j| ≤ 1/2 := by
  have he (p : Copies J m) : |copy m v p| ≤ 1/2 := by
    have ht : 0 < Real.sqrt m := by positivity
    have h1 : |v p.1| ≤ ‖v‖ := PiLp.norm_apply_le v _
    rw [copy,abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith
  cases j
  · exact he _
  · simpa [spread] using he _

def filterCost (R B A : ℝ) := A^2*(1+2*R)*B^2*(2*loss R + ((1+R)*R)^2)

def recipe [DecidableEq J] (m : ℕ) (R A : ℝ) (f g : ℝ → ℝ) (hg : Continuous g)
    (v : V J) : PathSpace (Coordinates (Pair J m)) R :=
  A • recordVec R (spread m v) f g hg

variable [DecidableEq J]

lemma recipe_bounds (hm : 0 < m) {R A B q : ℝ} (hR : 0 < R) (hb : 0 ≤ B)
    (hq : 0 < q) (hcost : filterCost R B A ≤ (q/2)^2)
    {f g : ℝ → ℝ} (hg : Continuous g) (hf1 : Slow B f) (hg1 : Slow B g) :
    let F : V J → PathSpace (Coordinates (Pair J m)) R := recipe m R A f g hg
    (∀ x, ‖x‖ ≤ 1 → ‖F x‖ ≤ q) ∧
    (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F y - F x‖ ≤ q/2 * ‖y-x‖) := by
  intro F
  have h0 : 0 ≤ loss R := by unfold loss; positivity
  have hl (x : V J) (hx : ‖x‖ ≤ 1) : energy (spread m x) ≤ 2 := by
    rw [spread_energy hm]
    linarith [pow_le_one₀ (norm_nonneg x) hx (n := 2)]
  have hh (x y : V J) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      ‖F y - F x‖ ≤ q/2 * ‖y-x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold F recipe
    rw [← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_pow]
    have h1 := record_diff hR hb (hl x hx) (hl y hy) hg hf1 hg1
    rw [spread_sub,spread_energy hm] at h1
    have h2 : A^2*(1+2*R)*B^2*(2*loss R) ≤ (q/2)^2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity :
        0 ≤ A^2*(1+2*R)*B^2)).trans hcost
    linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg A),
      mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖y-x‖)]
  refine ⟨?_,hh⟩
  have hz : ‖F 0‖ ≤ q/2 := by
    have he : spread m (0 : V J) = 0 := by ext j; cases j <;> simp [spread,copy]
    apply le_of_sq_le_sq _ (by positivity)
    unfold F recipe
    rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    have h1 := record_zero (K := Pair J m) hR hb hg hf1 hg1
    have h2 : A^2*(1+2*R)*B^2*(((1+R)*R)^2) ≤ (q/2)^2 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity : 0 ≤ 2*loss R))
        (by positivity : 0 ≤ A^2*(1+2*R)*B^2)).trans hcost
    linarith only [h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg A)]
  intro x hx
  have h1 := hh 0 x (by simp) hx
  rw [sub_zero] at h1
  linarith [norm_sub_norm_le (F x) (F 0),mul_le_of_le_one_right (by positivity : 0 ≤ q/2) hx]

/-- Existence of correlated shifts. The law is a sum of finitely many fair
signs. The auxiliary covariance is chosen after the row but before the
choice of the linear combination or the frequency. -/
theorem shift_vectors (hm : 0 < m) (hd : Fintype.card (I ⊕ I) ≤ Fintype.card J)
    {R A B q η : ℝ} (hR : 0 < R) (hb : 0 ≤ B) (hq : 0 < q) (hq' : q ≤ 1)
    (hη : 0 < η) (hcost : filterCost R B A ≤ (q/2)^2)
    (hA : 32*(2+4*R) ≤ 2*η^2*A^2)
    (f g : I → ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (hfg : ∀ i t, HasDerivAt (f i) (g i t) t)
    (hs : ∀ i, Slow B (f i) ∧ Slow B (g i)) :
    ∃ v : I → V J, (∀ i, ‖v i‖ ≤ q) ∧
      ∀ (w : I → ℝ) (t : ℝ), |t| ≤ R → 2 * ‖∑ i, w i • v i‖ < Real.sqrt m →
        ‖unifAvg (fun x => cis (∑ i, w i * form (spread m (v i)) x) *
          (cis (∑ i, w i * f i (t + form (spread m (v i)) x)) - 1))‖ ≤ η := by
  let F := fun i => (recipe m R A (f i) (g i) (hg i) :
    V J → PathSpace (Coordinates (Pair J m)) R)
  have h1 := fun i => recipe_bounds (J := J) hm hR hb hq hcost (hg i) (hs i).1 (hs i).2
  obtain ⟨v,hv,he⟩ := gram_unit F hd hq' (fun i => (h1 i).1)
    (fun i x y hx hy => ((h1 i).2 x y hx hy).trans (by
      nlinarith [norm_nonneg (y-x)]))
  refine ⟨v,hv,?_⟩
  intro w t ht hsmall
  let b := ∑ i, w i • v i
  let a := fun i => spread m (v i)
  let z := ∑ i, w i • recordVec R (a i) (f i) (g i) (hg i)
  have hbz : ‖b‖^2 = A^2 * ‖z‖^2 := by
    have he' : ‖b‖ = ‖A • z‖ := by
      unfold b
      rw [he]
      unfold F recipe z a
      rw [smul_sum]
      simp_rw [smul_comm A]
    rw [he',norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp_rw [← spread_sum]
  refine phase_cancellation _ _ (spread_small hsmall hm _ le_rfl) hη ?_
  have hrecord := record_sum R a f g hg hfg w hR ht
  rw [spread_energy hm,hbz]
  change 32 * ‖profile (fun x => ∑ i, w i * f i (t + form (a i) x))‖^2 ≤ _
  change _ ≤ (2 + 4*R)*‖z‖^2 at hrecord
  linarith only [hrecord,mul_le_mul_of_nonneg_right hA (sq_nonneg ‖z‖)]

end Spread
#check shift_vectors
#print axioms shift_vectors

/-! ### Realizing and clipping the finite law -/
section Law
variable {K : Type} [Fintype K]

open scoped ENNReal

def coins (K : Type) [Fintype K] : Measure (Cube K) := by
  classical
  exact ((Fintype.card (Cube K):ℝ≥0∞)⁻¹) • Measure.count

instance coins_prob (K : Type) [Fintype K] : IsProbabilityMeasure (coins K) := by
  classical
  constructor
  unfold coins
  rw [smul_apply, smul_eq_mul, Measure.count_apply_finite Set.univ (Set.toFinite _)]
  simp only [Set.toFinite_toFinset,Set.toFinset_univ,card_univ]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

lemma integral_coins {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Cube K → E) : ∫ x, f x ∂coins K = unifAvg f := by
  classical
  unfold coins unifAvg
  rw [integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast]

def coinLaw (U : Cube K → I → ℝ) := (coins K).map U

omit [Fintype I] in
lemma measurable_coins (U : Cube K → I → ℝ) : Measurable U := by
  classical
  exact measurable_of_finite _

omit [Fintype I] in
instance coinLaw_prob (U : Cube K → I → ℝ) : IsProbabilityMeasure (coinLaw U) := by
  constructor
  rw [coinLaw, Measure.map_apply (measurable_coins _) MeasurableSet.univ,Set.preimage_univ,measure_univ]

private lemma avg_cast {E : Type} [AddCommMonoid E] [Module ℝ E] [Fintype (Cube K)]
    (F : Cube K → E) : unifAvg F = (Fintype.card (Cube K):ℝ)⁻¹ • ∑ x, F x := by
  unfold unifAvg
  congr 1
  · congr 3
    exact Subsingleton.elim _ _
  · congr 1
    ext1
    simp

lemma pair_average {E : Type} [AddCommMonoid E] [Module ℝ E] (F : Cube K → Cube K → E) :
    unifAvg (fun x : Cube (K ⊕ K) => F (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      unifAvg (fun x => unifAvg (F x)) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow K K Bool
  have he : Fintype.card (Cube (K ⊕ K)) = Fintype.card (Cube K) * Fintype.card (Cube K) :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hs : (∑ x : Cube (K ⊕ K), F (x ∘ Sum.inl) (x ∘ Sum.inr)) =
      ∑ x, ∑ y, F x y := by
    rw [← Fintype.sum_prod_type (fun p : Cube K × Cube K => F p.1 p.2)]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp only [avg_cast,he,hs,Nat.cast_mul,mul_inv,← smul_sum,smul_smul]

omit [Fintype I] in
lemma coinLaw_diff (U : Cube K → I → ℝ) (F : (I → ℝ) → ℂ) (hF : Measurable F) :
    (∫ u, F u ∂differences (coinLaw U)) =
      unifAvg (fun x : Cube (K ⊕ K) => F (U (x ∘ Sum.inl)-U (x ∘ Sum.inr))) := by
  classical
  have hU := measurable_coins U
  have hm : Measurable (fun x : (I → ℝ) × (I → ℝ) => F (x.1-x.2)) :=
    hF.comp (measurable_fst.sub measurable_snd)
  unfold differences coinLaw
  rw [integral_map (measurable_fst.sub measurable_snd).aemeasurable hF.aestronglyMeasurable,
    Measure.map_prod_map _ _ hU hU]
  change ∫ x, F (x.1 - x.2) ∂Measure.map (Prod.map U U) ((coins K).prod (coins K)) = _
  rw [integral_map (hU.prodMap hU).aemeasurable hm.aestronglyMeasurable]
  let G := fun p : Cube K × Cube K => F (U p.1-U p.2)
  have hi : Integrable G ((coins K).prod (coins K)) := Integrable.of_finite
  change ∫ x, G x ∂(coins K).prod (coins K) = _
  rw [integral_prod _ hi,integral_coins]
  simp_rw [integral_coins]
  exact (pair_average (fun x y => F (U x-U y))).symm

def charge (c u : I → ℝ) : ℝ := ∑ i, u i ^ 2 * c i ^ 2

def cut (c : I → ℝ) (ε : ℝ) (u : I → ℝ) := if charge c u ≤ ε then u else 0

lemma cut_charge {ε : ℝ} (hε : 0 < ε) (c : I → ℝ) (U : Cube K → I → ℝ) :
    ∀ᵐ u ∂coinLaw (fun x => cut c ε (U x)), ∑ i, u i^2 * c i^2 ≤ ε := by
  have h1 : MeasurableSet {u : I → ℝ | ∑ i, u i^2 * c i^2 ≤ ε} :=
    measurableSet_le (by fun_prop) measurable_const
  apply (ae_map_iff (measurable_coins _).aemeasurable h1).mpr
  refine ae_of_all _ fun x => ?_
  change charge c (cut c ε (U x)) ≤ ε
  unfold cut
  split
  · assumption
  · simpa [charge] using hε.le

lemma cut_point {ε : ℝ} (hε : 0 < ε) (c u v : I → ℝ) {F : (I → ℝ) → ℂ}
    (hn : ∀ u, ‖F u‖ ≤ 2) :
    ‖F (cut c ε u - cut c ε v) - F (u-v)‖ ≤ 4/ε * (charge c u + charge c v) := by
  have hu : 0 ≤ charge c u := sum_nonneg fun _ _ => by positivity
  have hv : 0 ≤ charge c v := sum_nonneg fun _ _ => by positivity
  by_cases ht : charge c u ≤ ε ∧ charge c v ≤ ε
  · rw [cut,ite_eq_left ht.1,cut,ite_eq_left ht.2,sub_self,norm_zero]
    positivity
  have he : ε ≤ charge c u + charge c v := by
    push Not at ht
    by_cases hx : charge c u ≤ ε
    · linarith [ht hx]
    linarith
  refine (norm_sub_le _ _).trans ?_
  have h4 : 4 ≤ 4/ε * (charge c u + charge c v) :=
    calc (4:ℝ) = 4/ε * ε := (div_mul_cancel₀ _ hε.ne').symm
         _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  exact (add_le_add (hn _) (hn _)).trans (by linarith)

lemma clip_error {ε : ℝ} (hε : 0 < ε) (c : I → ℝ) (U : Cube K → I → ℝ)
    {F : (I → ℝ) → ℂ} (hn : ∀ u, ‖F u‖ ≤ 2) (hf : Measurable F) :
    ‖(∫ u, F u ∂differences (coinLaw (fun x => cut c ε (U x)))) -
      unifAvg (fun x : Cube (K ⊕ K) => F (U (x ∘ Sum.inl) - U (x ∘ Sum.inr)))‖ ≤
        8/ε * unifAvg (fun x => charge c (U x)) := by
  rw [coinLaw_diff _ _ hf,← unifAvg_sub]
  refine (norm_unifAvg_le _).trans ?_
  refine (unifAvg_mono (fun x : Cube (K ⊕ K) =>
    cut_point hε c (U (x ∘ Sum.inl)) (U (x ∘ Sum.inr)) hn)).trans_eq ?_
  rw [unifAvg_mul_left,pair_average (fun x y => charge c (U x)+charge c (U y))]
  simp_rw [unifAvg_add,unifAvg_const]
  ring

end Law

section Error
variable {J : Type} [Fintype J] [DecidableEq J] {m : ℕ}

def rawShift (h : I → ℝ) (m : ℕ) (v : I → V J) (x : Cube (Copies J m)) (i : I) :=
  h i * form (copy m (v i)) x

omit [DecidableEq J] in
lemma raw_charge {h c : I → ℝ} (hv : ∑ i, h i ^ 2 * c i ^ 2 ≤ 1) (hm : 0 < m)
    {q : ℝ} {v : I → V J} (hb : ∀ i, ‖v i‖ ≤ q) :
    unifAvg (fun x => charge c (rawShift h m v x)) ≤ q^2 := by
  unfold charge rawShift
  rw [unifAvg_sum]
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg q) hv)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [mul_pow,mul_right_comm _ _ (c i^2),unifAvg_mul_left, form_sq, copy_energy hm]
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
    (by positivity : 0 ≤ h i^2*c i^2)]

omit [DecidableEq J] [Fintype I] in
lemma raw_pair (h : I → ℝ) (m : ℕ) (v : I → V J) (x : Cube (Pair J m)) :
    rawShift h m v (x ∘ Sum.inl) - rawShift h m v (x ∘ Sum.inr) =
      fun i => h i * form (spread m (v i)) x := by
  ext i
  rw [Pi.sub_apply,rawShift,rawShift,form_spread,mul_sub]

def moment (R : ℝ) := 8 * (1 + R^4 + 12)

lemma moment_bound (hm : 0 < m) {v : V J} (hv : ‖v‖ ≤ 1)
    {t R : ℝ} (ht : |t| ≤ R) :
    unifAvg (fun x => |t+form (spread m v) x|^3) ≤ moment R := by
  have h1 (x : ℝ) : |t+x|^3 ≤ 8*(1+R^4+x^4) := by
    have he : |t+x|^3 ≤ (2*max R |x|)^3 := by
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 3
      linarith [le_max_left R |x|,le_max_right R |x|]
    have h2 (y : ℝ) : y^3 ≤ 1+y^4 := by
      have h0 : 0 ≤ y^2+y+1 := by nlinarith [sq_nonneg (y+1/2)]
      rcases le_total y 1 with h|h
      · nlinarith [mul_nonneg (sub_nonneg.mpr h) h0, sq_nonneg (y^2)]
      have h1' : 0 ≤ y := by linarith
      nlinarith [mul_nonneg (pow_nonneg h1' 3) (sub_nonneg.mpr h)]
    refine he.trans ?_
    rw [mul_pow]
    have h3 : (max R |x|)^4 ≤ R^4+x^4 := by
      rcases le_total R |x| with h|h
      · rw [max_eq_right h,show |x|^4 = x^4 by
          rw [show 4=2*2 from rfl,pow_mul,sq_abs,pow_mul]]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    linarith [h2 (max R |x|)]
  refine (unifAvg_mono (fun x => h1 (form (spread m v) x))).trans ?_
  rw [unifAvg_mul_left,unifAvg_add,unifAvg_const]
  have h4 := form_fourth (spread m v)
  rw [spread_energy hm] at h4
  have h5 : (2 * ‖v‖^2)^2 ≤ 2^2 := pow_le_pow_left₀ (by positivity)
    (by nlinarith [norm_nonneg v]) 2
  unfold moment
  linarith

lemma packet_average {h c : I → ℝ} (hh : ∀ i, 0 < h i) (hc : ∀ i, 0 ≤ c i ∧ c i < 1)
    {δ : ℝ} (hd : 0 < δ) (hr : ∀ i, c i = 0 ∨ h i ≤ δ * coordS c i)
    (hv : ∑ i, h i^2*c i^2 ≤ 1) (hm : 0 < m) {v : I → V J} (hb : ∀ i, ‖v i‖ ≤ 1)
    (x : Cube I) {t R : ℝ} (ht : |t| ≤ R) :
    unifAvg (fun y => ‖packet h (coordS c) (parameter c)
        (fun i => h i * form (spread m (v i)) y) x t -
      model h c x (fun i => t + form (spread m (v i)) y)‖) ≤ 2*δ * moment R := by
  refine (unifAvg_mono (fun y => packet_model hh hc hd hr (fun i => form (spread m (v i)) y)
    x t)).trans ?_
  rw [unifAvg_sum]
  have hp : 0 ≤ 2*δ*moment R := by unfold moment; positivity
  refine le_trans ?_ (mul_le_of_le_one_right hp hv)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [unifAvg_mul_left]
  exact (mul_le_mul_of_nonneg_left (moment_bound hm (hb i) ht)
    (by positivity : 0 ≤ 2*δ*(h i^2*c i^2))).trans_eq (by ring)

end Error

#check clip_error
#print axioms clip_error
#check packet_average
#print axioms packet_average

/-! ### Uniform comparison on every sign string -/

def coeff (h c : I → ℝ) (x : Cube I) (i : I) :=
  -(bit i x-c i) * (h i*c i/coordS c i)

def active (h c : I → ℝ) (δ : ℝ) (i : I) :=
  if c i = 0 then δ * coordS c i else h i

lemma model_expand (h c U : I → ℝ) (δ : ℝ) (x : Cube I) (t : ℝ) :
    model h c x (fun i => t+U i) - wave c x (fun i => h i * U i) * cis (-linear h c x*t) =
      cis (-linear h c x*t) * (cis (∑ i, coeff h c x i * U i) *
        (cis (∑ i, coeff h c x i * bend (active h c δ i) (c i) (t+U i)) - 1)) := by
  have hw : -linear (fun i => h i * U i) c x = ∑ i, coeff h c x i * U i := by
    unfold linear
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by unfold coeff; ring
  have hm : ∑ i, phase (h i) (c i) (coordS c i) (x i) (t + U i) =
      -linear h c x*t + (∑ i, coeff h c x i * U i) +
        (∑ i, coeff h c x i * bend (active h c δ i) (c i) (t+U i)) := by
    unfold linear
    rw [← sum_neg_distrib,sum_mul,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hz : c i = 0
    · simp [phase,coeff,hz]
    · simp only [phase,coeff,active,ite_eq_right hz,bit]
      ring
  rw [model,hm,cis_add,cis_add,wave,hw]
  ring

lemma spread_size (h c : I → ℝ) :
    ∃ m : ℕ, 0 < m ∧ ∀ (v : I → V (I ⊕ I)), (∀ i, ‖v i‖ ≤ 1) →
      ∀ x, 2 * ‖∑ i, coeff h c x i • v i‖ < Real.sqrt m := by
  classical
  let D := fun x => ∑ i, |coeff h c x i|
  let M := ∑ x : Cube I, D x
  obtain ⟨m,hm⟩ := exists_nat_gt ((2*M)^2)
  have hp : (0:ℝ) < m := lt_of_le_of_lt (sq_nonneg _) hm
  refine ⟨m,by exact_mod_cast hp,?_⟩
  intro v hv x
  have hnorm : ‖∑ i, coeff h c x i • v i‖ ≤ M := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (show D x ≤ M from
      single_le_sum (f := D) (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)))
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hv _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm (by norm_num))
    (by nlinarith [Real.sq_sqrt hp.le,Real.sqrt_nonneg (m:ℝ)])

lemma scales {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ∃ q A δ : ℝ, 0 < q ∧ q ≤ 1 ∧ 8/ε*q^2 ≤ ε/4 ∧
      0 < δ ∧ δ ≤ 1 ∧ 2*δ*moment R ≤ ε/4 ∧
      filterCost R (10*δ) A ≤ (q/2)^2 ∧ 32*(2+4*R) ≤ 2*(ε/4)^2*A^2 := by
  let q := min 1 (ε/8)
  let A := Real.sqrt (32*(2+4*R)/(2*(ε/4)^2))
  have hq : 0 < q := by unfold q; positivity
  have hA : 32*(2+4*R) ≤ 2*(ε/4)^2*A^2 := by
    unfold A
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
  have hc : Continuous (fun d => filterCost R (10*d) A) := by unfold filterCost; fun_prop
  have hm : Continuous (fun d => 2*d*moment R) := by fun_prop
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, filterCost R (10*d) A < (q/2)^2 :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simp [filterCost]; positivity))
  have he' : ∀ᶠ d : ℝ in 𝓝[>] 0, 2*d*moment R < ε/4 :=
    (hm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simp; positivity))
  have hs : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,h1,h2,h3⟩ := (hp.and (hs.and (he'.and he))).exists
  refine ⟨q,A,d,hq,min_le_left _ _,?_,hd,h1.le,h2.le,h3.le,hA⟩
  have hq' : q ≤ ε/8 := min_le_right _ _
  rw [div_mul_eq_mul_div,div_le_iff₀ hε]
  nlinarith [pow_le_pow_left₀ hq.le hq' 2]

def gap (h c : I → ℝ) (x : Cube I) (t : ℝ) (u : I → ℝ) :=
  packet h (coordS c) (parameter c) u x t - wave c x u * cis (-linear h c x*t)

lemma gap_measurable (h c : I → ℝ) (x : Cube I) (t : ℝ) :
    Measurable (gap h c x t) := by
  unfold gap wave packet blaschke linear cis
  fun_prop

lemma gap_bound (h : I → ℝ) {c : I → ℝ} (hc : ∀ i, 0 ≤ c i ∧ c i < 1)
    (x : Cube I) (t : ℝ) (u : I → ℝ) : ‖gap h c x t u‖ ≤ 2 := by
  unfold gap
  refine (norm_sub_le _ _).trans ?_
  rw [norm_packet _ _ _ _ (parameter_bounds hc),wave,norm_mul,norm_cis,norm_cis]
  norm_num

/-- Uniform comparison with an actual finite probability measure supported
on the required ellipsoid. The scale `δ` depends only on `ε` and `R`. -/
theorem shiftComparison : ShiftComparison := by
  classical
  intro ε R hε hR
  obtain ⟨q,A,δ,hq,hq',hcq,hd,hd',hmom,hcost,hA⟩ := scales hε hR
  refine ⟨δ,hd,?_⟩
  intro J inst h c hh hc hr hv
  let a := active h c δ
  have hca (i : J) : |c i| < 1 := by rw [abs_of_nonneg (hc i).1]; exact (hc i).2
  have hs (i : J) : 0 < a i ∧ a i ≤ δ*coordS c i := by
    by_cases hz : c i = 0
    · have hs' : 0 < coordS c i := Real.sqrt_pos_of_pos (by rw [hz]; norm_num)
      simp only [a,active,ite_eq_left hz]
      exact ⟨mul_pos hd hs',le_rfl⟩
    · simp only [a,active,ite_eq_right hz]
      exact ⟨hh i,(hr i).resolve_left hz⟩
  have hslow := fun i => both_slow (hs i).1 (hc i).1 (hc i).2
    (show coordS c i^2 = 1-c i^2 from Real.sq_sqrt (by nlinarith [(hc i).1,(hc i).2]))
    hd hd' (hs i).2
  obtain ⟨m,hm,hm'⟩ := spread_size h c
  obtain ⟨v,hv',hcmp⟩ := shift_vectors (J := J ⊕ J) hm le_rfl hR (by positivity) hq hq'
    (show 0 < ε/4 by positivity) hcost hA (fun i => bend (a i) (c i))
    (fun i => speed (a i) (c i)) (fun i => speed_continuous _ (hca i))
    (fun i => bend_deriv _ (hca i)) hslow
  have hv1 (i : J) := (hv' i).trans hq'
  let U := rawShift h m v
  let ν := coinLaw (fun x => cut c ε (U x))
  refine ⟨ν,inferInstance,cut_charge hε c U,?_⟩
  intro x t ht
  let F := gap h c x t
  let V' := fun (y : Cube (Pair (J ⊕ J) m)) i => form (spread m (v i)) y
  let G := fun y => F (fun i => h i * V' y i)
  let H := fun y => model h c x (fun i => t+V' y i) -
    wave c x (fun i => h i * V' y i) * cis (-linear h c x*t)
  have hclip : ‖(∫ u, F u ∂differences ν) - unifAvg G‖ ≤ ε/4 := by
    have h0 := clip_error hε c U (gap_bound h hc x t) (gap_measurable h c x t)
    unfold U at h0
    simp_rw [raw_pair] at h0
    exact h0.trans ((mul_le_mul_of_nonneg_left (raw_charge hv hm hv') (by positivity)).trans hcq)
  have hmod : ‖unifAvg G - unifAvg H‖ ≤ ε/4 := by
    rw [← unifAvg_sub]
    refine (norm_unifAvg_le _).trans ?_
    simp only [G,H,F,gap,sub_sub_sub_cancel_right]
    exact (packet_average hh hc hd hr hv hm hv1 x ht).trans hmom
  have hmodel : ‖unifAvg H‖ ≤ ε/4 := by
    unfold H
    simp_rw [model_expand h c _ δ]
    rw [avg_complex_mul,norm_mul,norm_cis,one_mul]
    exact hcmp (coeff h c x) t ht (hm' v hv1 x)
  change ‖∫ u, F u ∂differences ν‖ ≤ ε
  linarith [norm_sub_norm_le (∫ u, F u ∂differences ν) (unifAvg G),
    norm_sub_norm_le (unifAvg G) (unifAvg H)]

#check shiftComparison
#print axioms shiftComparison

end PartialComposition.ProductLaw.Tail.Shift

namespace PartialComposition.ProductLaw

/-- Forward product-law limit at the actual weighted cost. This uses only
infinitesimality, strictly positive weights and scale, and valid biases. -/
theorem LawL.forward {A : ℕ → Type} [∀ n, Fintype (A n)]
    {w b : ∀ n, A n → ℝ} (h : LawL w b) (hw : ∀ n i, 0 < w n i)
    (hb : ∀ n i, |b n i| ≤ 1) (hT : ∀ n, 0 < totalT (w n) (b n))
    (conv : Convention) (z : ℝ) :
    Tendsto (fun n => approxError conv (w n) (b n)
      (totalS (w n) (b n) + z * totalT (w n) (b n))) atTop
      (𝓝 (limitFactor conv * stdGaussianCDF (-z))) :=
  Tail.forward_of_shifts h hw hb hT Tail.Shift.shiftComparison conv z

#check LawL.forward
#print axioms LawL.forward

end PartialComposition.ProductLaw
