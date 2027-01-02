module

public import SignedTangent

@[expose] public section

/-! # Comparing the spherical loss with the centered row loss

We use `q` itself as integrating factor. Its normalizing constant cancels
both in this comparison and in the bound on the tilted mean at zero. -/
noncomputable section
namespace SphericalCovering.SignedLoss
open SignedTangent MeasureTheory Real Set

variable {n t x y z γ ν K : ℝ}

def alpha (n : ℝ) := (n-1)/n
def c (n t : ℝ) := 1-t^2/n
def scale (n t : ℝ) := t/c n t
def shift (n t x : ℝ) := t*(x-t)/c n t
def theta (n K t : ℝ) := (n*(K-1)/(n-1)-t^2)/c n t

def D (n t x : ℝ) := 1 - C n t * H n t * R n n x + C n t * L n t * x
def Dp (n t x : ℝ) := C n t * L n t - C n t * H n t * Rp n n x

def phi (ν u : ℝ) := u^2/(2+ν*|u|)
def D1 (n t : ℝ) := 1/(0.795*t)-1/t^2+1/n+t/(0.795*n)

private lemma rise {g : ℝ → ℝ} (h : x ≤ y)
    (hd : ∀ z ∈ Icc x y, ∃ d, HasDerivAt g d z ∧ 0 ≤ d) : g x ≤ g y := by
  have hc : ContinuousOn g (Icc x y) := by
    intro z hz
    obtain ⟨_,he,_⟩ := hd z hz
    exact he.continuousAt.continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc x y) hc _ _ (left_mem_Icc.mpr h)
    (right_mem_Icc.mpr h) h
  · intro z hz
    obtain ⟨_,he,_⟩ := hd z (interior_subset hz)
    exact he.differentiableAt.differentiableWithinAt
  intro z hz
  obtain ⟨_,he,hp⟩ := hd z (interior_subset hz)
  rwa [he.deriv]

private lemma mid (hx : x ∈ band n) (hy : y ∈ band n) (hz : z ∈ Icc x y) :
    z ∈ band n := ⟨hx.1.trans_le hz.1,hz.2.trans_lt hy.2⟩

variable (hn : 3 < n)
include hn

lemma c_pos (ht : t ∈ band n) : 0 < c n t := by
  have hp : 0 < n := by linarith
  have hr := rad_pos hp ht
  rw [c,sub_pos,div_lt_iff₀ hp]
  unfold rad at hr
  linarith

lemma scale_pos (ht : t ∈ band n) (ht0 : 0 < t) : 0 < scale n t :=
  div_pos ht0 (c_pos hn ht)

lemma alpha_bounds : 0 < alpha n ∧ alpha n ≤ 1 := by
  have hp : 0 < n := by linarith
  exact ⟨div_pos (by linarith) hp,(div_le_one hp).mpr (by linarith)⟩

lemma D_zero (ht : t ∈ band n) : D n t t = 0 := by
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) ht
  have ha := A_pos (by linarith) (by linarith : 2 < n-1) ht
  have he : slope n t*(H n t-t) = R n n t-L n t := by
    unfold SignedTangent.slope gap H L
    field_simp
    unfold A
    ring
  have h := congrArg (fun a => a*(H n t-t)) (C_eq hn ht)
  rw [priceSlope_eq hn ht] at h
  unfold D
  linarith only [h,congrArg (fun a => C n t*H n t*a) he]

lemma D_deriv (t : ℝ) (hx : x ∈ band n) : HasDerivAt (D n t) (Dp n t x) x := by
  refine ((((R_deriv (by linarith) (by linarith : 2 < n) hx).const_mul
    (C n t*H n t)).const_sub 1).add ((hasDerivAt_id' x).const_mul (C n t*L n t))).congr_deriv ?_
  unfold Dp
  ring

private def weighted (n t x : ℝ) :=
  q n (n-1) t - q n (n-1) x + C n t*(H n t*I n x-L n t*J n (n-1) x)

private lemma weighted_eq (t : ℝ) (hx : x ∈ band n) :
    weighted n t x = q n (n-1) x * b n t x := by
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) hx
  unfold weighted b e L H
  field_simp

private lemma weighted_zero (ht : t ∈ band n) : weighted n t t = 0 := by
  have hq := q_pos (by linarith) (by linarith : 2 < n-1) ht
  rw [weighted_eq hn t ht]
  simp [b,e,hq.ne',mul_comm]

private lemma weighted_deriv (t : ℝ) (hx : x ∈ band n) :
    HasDerivAt (weighted n t) (f n (n-1) x*D n t x) x := by
  have hm : 2 < n-1 := by linarith
  refine (((q_deriv n x hm).const_sub _).add ((((I_deriv hn hx).const_mul (H n t)).sub
    ((J_deriv (by linarith) hm hx).const_mul (L n t))).const_mul (C n t))).congr_deriv ?_
  unfold D
  ring

lemma loss_deriv (t : ℝ) (hx : x ∈ band n) :
    HasDerivAt (fun z => q n (n-1) z * b n t z) (f n (n-1) x*D n t x) x := by
  apply (weighted_deriv hn t hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz using (weighted_eq hn t hz).symm

/-- The root makes the score slope `2 C L - t/(nc)`. -/
lemma Dp_eq (ht : t ∈ band n) (hr : H n t = K*L n t) :
    Dp n t t = 2*C n t*L n t - scale n t/n := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hc := c_pos hn ht
  have hd := rad_pos hp ht
  have haux : C n t*H n t*Rp n n t = scale n t/n - C n t*L n t := by
    have he := root_eq hn ht hr
    have hC := root_C hn ht hr
    rw [hr,Rp]
    rw [show scale n t/n = t/rad n t by unfold scale c rad; field_simp]
    field_simp at he hC ⊢
    unfold rad
    apply mul_right_cancel₀ hm.ne'
    linarith only [congrArg (fun a => C n t*L n t*n*a) he,hC]
  rw [Dp,haux]
  ring

lemma score_floor (ht : t ∈ band n) (ht0 : 0 < t) (hr : H n t = K*L n t)
    (hg : 1 ≤ γ) (hθ : γ ≤ 2/theta n K t) :
    alpha n * γ * scale n t ≤ Dp n t t := by
  have hp : 0 < n := by linarith
  have hs := scale_pos hn ht ht0
  have he : C n t*L n t*theta n K t = scale n t := by
    rw [theta,← mul_div_assoc,root_C hn ht hr,scale]
  have hθp : 0 < theta n K t := pos_of_mul_pos_right (he.symm ▸ hs : 0 < C n t*L n t*theta n K t)
    (mul_pos (C_pos hn ht) (L_pos hn ht)).le
  have he' : 2/theta n K t * scale n t = 2*C n t*L n t := by
    rw [← he]; field_simp
  rw [Dp_eq hn ht hr,← he',alpha]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hθp).mp hθ) hp.le,
    mul_le_mul_of_nonneg_right hg hθp.le]

lemma score_left (ht : t ∈ band n) (hx : x ∈ band n) (hxt : x ≤ t) :
    Dp n t t * (t-x) ≤ -D n t x := by
  let g := fun z => D n t z - Dp n t t*(z-t)
  suffices g x ≤ g t by unfold g at this; rw [D_zero hn ht] at this; linarith
  apply rise hxt
  intro z hz
  refine ⟨_,(D_deriv hn t (mid hx ht hz)).sub
    (((hasDerivAt_id' z).sub_const t).const_mul (Dp n t t)),?_⟩
  unfold Dp
  linarith only [mul_le_mul_of_nonneg_left (Rp_mono (by linarith) (by linarith : 2 < n)
    (mid hx ht hz) ht hz.2) (mul_pos (C_pos hn ht) (H_pos hn ht)).le]

lemma score_right (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n) (htx : t ≤ x) :
    Dp n t t * t * (x-t) / x ≤ D n t x := by
  let g := fun z => D n t z - Dp n t t*t*(z-t)/z
  suffices g t ≤ g x by unfold g at this; rw [D_zero hn ht] at this; simpa [sub_nonneg] using this
  apply rise htx
  intro z hz
  have hz' := mid ht hx hz
  have hzp := ht0.trans_le hz.1
  refine ⟨_,(D_deriv hn t hz').sub (((((hasDerivAt_id' z).sub_const t).const_mul
    (Dp n t t*t))).fun_div (hasDerivAt_id' z) hzp.ne'),?_⟩
  have hr := scaled_Rp (by linarith) (by linarith : 2 < n) ht hz' ht0 hz.1
  have h := pow_le_pow_left₀ ht0.le hz.1 2
  unfold Dp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hr (mul_pos (C_pos hn ht) (H_pos hn ht)).le,
    mul_le_mul_of_nonneg_left h (mul_pos (C_pos hn ht) (L_pos hn ht)).le]

/-- On the right one retains the full `γ` in the quadratic estimate. -/
theorem right (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ band n) (htx : t ≤ x)
    (hg : 0 ≤ γ) (hs : alpha n * γ * scale n t ≤ Dp n t t) :
    alpha n^2 * γ * shift n t x ^ 2 / 2 ≤ b n t x := by
  have hp : 0 < n := by linarith
  have hx0 := ht0.trans_le htx
  have hq := q_pos hp (by linarith : 2 < n-1) hx
  have hf : 0 < f n (n-1) x := f_pos hp hx
  have ha := (alpha_bounds hn).1
  have hsc := scale_pos hn ht ht0
  have hdp := (mul_nonneg (mul_nonneg ha.le hg) hsc.le).trans hs
  have hi : f n (n-1) x * (Dp n t t*t/x) * (x-t)^2/2 ≤ weighted n t x := by
    let g := fun z => weighted n t z - f n (n-1) x * (Dp n t t*t/x) * (z-t)^2/2
    suffices g t ≤ g x by simpa [g,weighted_zero hn ht,sub_nonneg] using this
    apply rise htx
    intro z hz
    have hz' := mid ht hx hz
    have hz0 := ht0.trans_le hz.1
    have hd : Dp n t t*t*(z-t)/x ≤ D n t z := (div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg hdp ht0.le) (sub_nonneg.mpr hz.1)) hz0 hz.2).trans
        (score_right hn ht ht0 hz' hz.1)
    have hd' : 0 ≤ Dp n t t*t*(z-t)/x := by have := sub_nonneg.mpr hz.1; positivity
    have hff : f n (n-1) x ≤ f n (n-1) z := by
      apply rpow_le_rpow (rad_pos hp hx).le _ (by linarith)
      exact sub_le_sub_left (pow_le_pow_left₀ hz0.le hz.2 2) _
    refine ⟨_,(weighted_deriv hn t hz').sub (((((hasDerivAt_id' z).sub_const t).pow 2).const_mul
      (f n (n-1) x * (Dp n t t*t/x))).div_const 2),?_⟩
    norm_num
    rw [← div_mul_eq_mul_div] at hd hd'
    linarith only [mul_le_mul hff hd hd' (hf.le.trans hff)]
  rw [weighted_eq hn t hx] at hi
  have hb : alpha n * scale n t ≤ f n (n-1) x/q n (n-1) x * (t/x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (hazard_lower hn hx) (div_pos ht0 hx0).le)
    have hc := c_pos hn ht
    have hr := rad_pos hp hx
    have he : alpha n * scale n t = (n-1)*t/rad n t := by unfold alpha scale c rad; field_simp
    rw [he,show (n-1)*x/rad n x*(t/x) = (n-1)*t/rad n x by field_simp]
    exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) ht0.le) hr
      (sub_le_sub_left (pow_le_pow_left₀ ht0.le htx 2) _)
  have he := mul_le_mul hb hs (by positivity) (by positivity)
  have hv : shift n t x = scale n t * (x-t) := by unfold scale shift; ring
  rw [hv]
  apply le_of_mul_le_mul_left _ hq
  have h' := mul_le_mul_of_nonneg_left he hq.le
  rw [show q n (n-1) x * (f n (n-1) x / q n (n-1) x * (t/x) * Dp n t t) =
    f n (n-1) x * (Dp n t t*t/x) by field_simp] at h'
  linarith only [hi,mul_le_mul_of_nonneg_right h' (sq_nonneg (x-t))]

omit hn in
private lemma pi_bound : π ≤ 22/7 := by
  let g := fun x : ℝ => x^7/7 - 4*x^6/6 + x^5 - 4*x^3/3 + 4*x - 4*arctan x
  have h : g 0 ≤ g 1 := by
    apply rise zero_le_one
    intro x _
    have hd := hasDerivAt_id' x
    refine ⟨_,(((((hd.pow 7).div_const 7).sub (((hd.pow 6).const_mul 4).div_const 6)).add
      (hd.pow 5)).sub (((hd.pow 3).const_mul 4).div_const 3)).add (hd.const_mul 4) |>.sub
      ((hasDerivAt_arctan x).const_mul 4),?_⟩
    norm_num
    field_simp
    linarith only [mul_nonneg (by positivity : 0 ≤ x^4) (by positivity : 0 ≤ (1-x)^4)]
  norm_num [g,arctan_one] at h
  linarith

omit hn in
/-- A Gaussian majorant already suffices in all the stated dimension ranges.
No absolute normalization of Hausdorff measure or Gamma function is needed. -/
lemma tilted_zero (hN : 322 ≤ n) : R n n 0 ≤ 1/0.795 := by
  have hp : 0 < n := by linarith
  have hm : 2 < n := by linarith
  have h0 : (0:ℝ) ∈ band n := ⟨neg_neg_of_pos (sqrt_pos_of_pos hp),sqrt_pos_of_pos hp⟩
  let r := (n-2)/(2*n)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have hG : IntegrableOn (fun x : ℝ => exp (-r * x^2)) (Ioi (0:ℝ)) := by
    apply Integrable.of_integral_ne_zero
    rw [integral_gaussian_Ioi]
    positivity
  have hJ : J n n 0 = n^((n-2)/2) := by
    unfold J f rad
    simp only [zero_pow (by decide : 2 ≠ 0),sub_zero]
    field_simp
  rw [R,hJ,q,intervalIntegral.integral_of_le (sqrt_nonneg _),integral_Ioc_eq_integral_Ioo,
    ← integral_div]
  have hsub : Ioo (0:ℝ) (√n) ⊆ Ioi 0 := fun _ h => h.1
  have hc : Continuous (fun x => f n n x / n^((n-2)/2)) := (f_cont n hm).div_const _
  apply le_trans (setIntegral_mono_on (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (hG.mono_set hsub) measurableSet_Ioo ?_)
  · apply le_trans (setIntegral_mono_set hG (Filter.Eventually.of_forall fun x =>
      (exp_pos _).le) (Filter.Eventually.of_forall fun _ h => hsub h))
    rw [integral_gaussian_Ioi]
    have hπ : π/r ≤ (2/0.795)^2 := by
      unfold r
      field_simp
      linarith only [mul_le_mul_of_nonneg_right pi_bound hp.le,hN]
    have hu := sqrt_le_sqrt hπ
    rw [sqrt_sq (by norm_num)] at hu
    linarith
  intro x hx
  have hx' : x ∈ band n := ⟨h0.1.trans hx.1,hx.2⟩
  have hx0 := rad_pos hp hx'
  rw [f,← div_rpow hx0.le hp.le,rpow_def_of_pos (div_pos hx0 hp),exp_le_exp]
  apply le_trans (mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hx0 hp))
    (by linarith : 0 ≤ (n-2)/2))
  unfold rad r
  field_simp
  linarith

lemma chord (ht : t ∈ band n) (ht0 : 0 < t) (hx : x ∈ Icc (0:ℝ) t)
    (h0 : R n n 0 ≤ 1/0.795) :
    t/H n x ≤ 1 + (1-x/t)*(t/0.795-1) := by
  have hp : 0 < n := by linarith
  have hm : 2 < n := by linarith
  have hz : (0:ℝ) ∈ band n := ⟨neg_neg_of_pos (sqrt_pos_of_pos hp),ht0.trans ht.2⟩
  have hx' := mid hz ht hx
  have hd (z : ℝ) (hz' : z ∈ band n) := R_deriv hp hm hz'
  have hc : ConvexOn ℝ (band n) (R n n) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ioo _ _)
      (fun z h => (hd z h).continuousAt.continuousWithinAt)
      (fun z h => (hd z (interior_subset h)).differentiableAt.differentiableWithinAt)
    intro u hu v hv huv
    rw [(hd u (interior_subset hu)).deriv,(hd v (interior_subset hv)).deriv]
    exact Rp_mono hp hm (interior_subset hu) (interior_subset hv) huv
  have h1 : 0 ≤ x/t := div_nonneg hx.1 ht0.le
  have h2 : 0 ≤ 1-x/t := sub_nonneg.mpr ((div_le_one ht0).mpr hx.2)
  have he := hc.2 hz ht h2 h1 (sub_add_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ ht0.ne'] at he
  have h3 : R n n t ≤ 1/t := by
    rw [R,div_le_div_iff₀ (J_pos hp hm ht) ht0,one_mul,mul_comm]
    exact (sub_pos.mp (A_pos hp hm ht)).le
  have h4 : 1/H n x ≤ R n n x := (div_le_iff₀ (H_pos hn hx')).mpr
    (by rw [mul_comm]; exact tilted_order hn hx')
  have hv := h4.trans (he.trans (add_le_add (mul_le_mul_of_nonneg_left h0 h2)
    (mul_le_mul_of_nonneg_left h3 h1)))
  apply (show t/H n x = t*(1/H n x) by ring).le.trans
  apply (mul_le_mul_of_nonneg_left hv ht0.le).trans
  field_simp
  linarith

def leftShift (n t x : ℝ) := scale n t * (t-x)

/-- Bound `α/l` on the entire left interval by the affine score used
in the scalar test. This includes the endpoint `x = 0`. -/
lemma inverse_hazard (ht : t ∈ band n) (ht0 : 0.795 ≤ t) (hx : x ∈ Icc (0:ℝ) t)
    (h0 : R n n 0 ≤ 1/0.795) :
    alpha n * scale n t * q n (n-1) x ≤
      f n (n-1) x * (1+D1 n t*leftShift n t x) := by
  have hp : 0 < n := by linarith
  have ht' : 0 < t := by linarith
  have hz : (0:ℝ) ∈ band n := ⟨neg_neg_of_pos (sqrt_pos_of_pos hp),ht'.trans ht.2⟩
  have hx' := mid hz ht hx
  have hH := H_pos hn hx'
  have hc := c_pos hn ht
  have hq := q_pos hp (by linarith : 2 < n-1) hx'
  have hf : 0 < f n (n-1) x := f_pos hp hx'
  have hu : 0 ≤ leftShift n t x := mul_nonneg (scale_pos hn ht ht').le (sub_nonneg.mpr hx.2)
  have h1 := chord hn ht ht' hx h0
  have h2 : t/H n x ≤ t/0.795 := by
    have he : 0 ≤ t/0.795 - 1 := sub_nonneg.mpr ((one_le_div (by norm_num)).mpr ht0)
    linarith only [h1,mul_nonneg (div_nonneg hx.1 ht'.le) he]
  have h3 : x/H n x ≤ 1 := by
    rw [div_le_one hH,H,le_div_iff₀ hq]
    exact (sub_pos.mp (A_pos hp (by linarith : 2 < n-1) hx')).le
  have h4 : t/H n x ≤ 1+(1/(0.795*t)-1/t^2)*leftShift n t x := by
    apply h1.trans
    rw [show (1-x/t)*(t/0.795-1) = (1/(0.795*t)-1/t^2)*(t*(t-x)) by field_simp]
    have hi : t*(t-x) ≤ leftShift n t x := by
      rw [leftShift,scale,div_mul_eq_mul_div,le_div_iff₀ hc]
      exact mul_le_of_le_one_right (mul_nonneg ht'.le (sub_nonneg.mpr hx.2))
        (sub_le_self _ (div_nonneg (sq_nonneg _) hp.le))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by nlinarith))))
  have htq : alpha n * scale n t * q n (n-1) x =
      f n (n-1) x * (t/H n x + (t/H n x + x/H n x)*(leftShift n t x/n)) := by
    have hr := rad_pos hp hx'
    have hrt := rad_pos hp ht
    have hm : 0 < n-1 := by linarith
    unfold H J leftShift scale alpha c rad
    unfold rad at hr hrt
    field_simp
    ring
  rw [htq]
  apply mul_le_mul_of_nonneg_left _ hf.le
  apply (add_le_add h4 (mul_le_mul_of_nonneg_right (add_le_add h2 h3)
    (div_nonneg hu hp.le))).trans
  unfold D1
  exact le_of_eq (by ring)

def posPhi (ν u : ℝ) := u^2/(2+ν*u)
def posPhi' (ν u : ℝ) := u*(4+ν*u)/(2+ν*u)^2

omit hn in
lemma posPhi_deriv (hv : 0 ≤ ν) (hx : 0 ≤ x) :
    HasDerivAt (posPhi ν) (posPhi' ν x) x := by
  refine (((hasDerivAt_id' x).pow 2).fun_div
    (((hasDerivAt_id' x).const_mul ν).const_add 2) (by positivity)).congr_deriv ?_
  simp only [posPhi',Pi.pow_apply]
  ring

omit hn in
theorem subsolution {d u : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ ν) (h1 : 1+d ≤ ν) (h2 : ν ≤ 2) :
    posPhi ν u + (1+d*u)*posPhi' ν u ≤ u := by
  have h3 : 2+4*d ≤ 3*ν := by linarith
  unfold posPhi posPhi'
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h3 (sq_nonneg u),
    mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ν*u^3)]

private lemma left_step (ht : t ∈ band n) (ht0 : 0.795 ≤ t) (hx : x ∈ Icc (0:ℝ) t)
    (h0 : R n n 0 ≤ 1/0.795) (hv : 0 ≤ ν) (h1 : 1+D1 n t ≤ ν) (h2 : ν ≤ 2)
    (hg : 0 ≤ γ) (hs : alpha n * γ * scale n t ≤ Dp n t t) :
    let u := leftShift n t x
    alpha n^2*γ*(f n (n-1) x*posPhi ν u + q n (n-1) x*scale n t*posPhi' ν u)
      ≤ f n (n-1) x * (-D n t x) := by
  intro u
  have hp : 0 < n := by linarith
  have ht' : 0 < t := by linarith
  have hz : (0:ℝ) ∈ band n := ⟨neg_neg_of_pos (sqrt_pos_of_pos hp),ht'.trans ht.2⟩
  have hx' := mid hz ht hx
  have hf : 0 < f n (n-1) x := f_pos hp hx'
  have ha := alpha_bounds hn
  have hu : 0 ≤ u := mul_nonneg (scale_pos hn ht ht').le (sub_nonneg.mpr hx.2)
  have hφ : 0 ≤ posPhi ν u := by unfold posPhi; positivity
  have hφ' : 0 ≤ posPhi' ν u := by unfold posPhi'; positivity
  have hd : alpha n*γ*u ≤ -D n t x := by
    rw [show u = scale n t*(t-x) from rfl,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx.2)).trans (score_left hn ht hx' hx.2)
  have hstep : alpha n*(f n (n-1) x*posPhi ν u + q n (n-1) x*scale n t*posPhi' ν u)
      ≤ f n (n-1) x*u := by
    have hi := inverse_hazard hn ht ht0 hx h0
    linarith only [mul_le_mul_of_nonneg_right hi hφ',mul_le_mul_of_nonneg_left
      (subsolution hu hv h1 h2) hf.le,mul_le_mul_of_nonneg_right ha.2 (mul_nonneg hf.le hφ)]
  linarith only [mul_le_mul_of_nonneg_left hstep (mul_nonneg ha.1.le hg),
    mul_le_mul_of_nonneg_left hd hf.le]

/-- The integrating factor `q` avoids division by hazard and comparison
at the singular endpoint of the spherical density. -/
theorem left (ht : t ∈ band n) (ht0 : 0.795 ≤ t) (hx : x ∈ Icc (0:ℝ) t)
    (h0 : R n n 0 ≤ 1/0.795) (hv : 0 ≤ ν) (h1 : 1+D1 n t ≤ ν) (h2 : ν ≤ 2)
    (hg : 0 ≤ γ) (hs : alpha n * γ * scale n t ≤ Dp n t t) :
    alpha n^2 * γ * phi ν (shift n t x) ≤ b n t x := by
  have hp : 0 < n := by linarith
  have ht' : 0 < t := by linarith
  have hz : (0:ℝ) ∈ band n := ⟨neg_neg_of_pos (sqrt_pos_of_pos hp),ht'.trans ht.2⟩
  have hx' := mid hz ht hx
  have hq := q_pos hp (by linarith : 2 < n-1) hx'
  let g := fun z => alpha n^2*γ * (q n (n-1) z * posPhi ν (leftShift n t z)) - weighted n t z
  have hi : g x ≤ g t := by
    apply rise hx.2
    intro z hz'
    have hzt : z ∈ Icc (0:ℝ) t := ⟨hx.1.trans hz'.1,hz'.2⟩
    have hu : 0 ≤ leftShift n t z :=
      mul_nonneg (scale_pos hn ht ht').le (sub_nonneg.mpr hzt.2)
    have du : HasDerivAt (leftShift n t) (-scale n t) z :=
      (((hasDerivAt_id' z).const_sub t).const_mul (scale n t)).congr_deriv (by ring)
    refine ⟨_,(((q_deriv n z (by linarith : 2 < n-1)).mul
      ((posPhi_deriv hv hu).comp z du)).const_mul (alpha n^2*γ)).sub
      (weighted_deriv hn t (mid hz ht hzt)),?_⟩
    simp only [Function.comp_apply]
    linarith only [left_step hn ht ht0 hzt h0 hv h1 h2 hg hs]
  have he : phi ν (shift n t x) = posPhi ν (leftShift n t x) := by
    have hu : 0 ≤ leftShift n t x :=
      mul_nonneg (scale_pos hn ht ht').le (sub_nonneg.mpr hx.2)
    rw [phi,show shift n t x = -leftShift n t x by unfold shift leftShift scale; ring,
      abs_neg,abs_of_nonneg hu,neg_sq,posPhi]
  have hgt : g t = 0 := by simp [g,leftShift,posPhi,weighted_zero hn ht]
  rw [hgt] at hi
  unfold g at hi
  rw [weighted_eq hn t hx'] at hi
  rw [he]
  apply le_of_mul_le_mul_left _ hq
  linarith only [hi]

omit hn in
/-- The actual two-sided bound (sig:positive) at a positive threshold.
The scalar tests concern only the box constants, never the spherical law. -/
theorem positive (hN : 322 ≤ n) (ht : t ∈ band n) (ht0 : 0.795 ≤ t)
    (hr : H n t = K*L n t) (hg : 1 ≤ γ) (hθ : γ ≤ 2/theta n K t)
    (hv : 0 ≤ ν) (h1 : 1+D1 n t ≤ ν) (h2 : ν ≤ 2)
    (hx : x ∈ band n) (hx0 : 0 ≤ x) :
    alpha n^2*γ*phi ν (shift n t x) ≤ b n t x := by
  have hn' : 3 < n := by linarith
  have ht' : 0 < t := by linarith
  have hs := score_floor hn' ht ht' hr hg hθ
  have hg' := zero_le_one.trans hg
  rcases le_total x t with h|h
  · exact left hn' ht ht0 ⟨hx0,h⟩ (tilted_zero hN) hv h1 h2 hg' hs
  apply le_trans _ (right hn' ht ht' hx h hg' hs)
  rw [phi,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (le_add_of_nonneg_right (mul_nonneg hv (abs_nonneg _)))

end SphericalCovering.SignedLoss
