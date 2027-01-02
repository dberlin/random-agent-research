module

public import ExteriorSlope

@[expose] public section

/-! Bounds for the two scalar kernels along the regular axis. At x=0
we recover the retained integral by continuity, without dividing by x. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.Axis
open Real SignedTangent Set Filter MeasureTheory Topology ConeTransfer
variable {s : Strip} {n : ℕ} {K x m : ℝ}

lemma retained_eq (hn : 3 < (n:ℝ)) (hx : x ∈ band n) : angularN n x = SignedTangent.R n n x := by
  by_cases h : x = 0
  · subst x
    have hp : 0 < (n:ℝ) := by linarith
    have hi : IntegrableOn (angularKernel n 0) (Ioi 0) := by
      by_contra h
      exact (mass_pos_ray hn hx).ne' (integral_undef h)
    have hc : ContinuousWithinAt (angularN n) (Ioi (0:ℝ)) 0 := by
      refine continuousWithinAt_of_dominated (F := fun x y => angularZ n x y * angularKernel n x y)
        ?_ ?_ hi ?_
      · exact Eventually.of_forall fun x => (show Measurable (fun y => angularZ n x y * angularKernel n x y)
          by unfold angularZ angularKernel;fun_prop).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with x hx'
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        change 0 < x at hx'
        change 0 < y at hy
        have hz : angularZ n x y ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
          (le_add_of_nonneg_right (by positivity)))
        rw [Real.norm_eq_abs,abs_of_nonneg (by unfold angularZ angularKernel;positivity)]
        refine le_trans (mul_le_of_le_one_left (by unfold angularKernel;positivity) hz) ?_
        unfold angularKernel
        apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
        exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith [mul_pos hx' hy]) hp.le)
      filter_upwards with y
      apply ContinuousAt.continuousWithinAt
      unfold angularZ angularKernel
      have h : 0 < 1+(2*0*y+y^2)/(n:ℝ) := by simp;positivity
      have hy : ContinuousAt (fun x : ℝ => 1+(2*x*y+y^2)/(n:ℝ)) 0 := by fun_prop
      exact (hy.sqrt.inv₀ (sqrt_pos.mpr h).ne').mul (hy.rpow_const (Or.inl h.ne'))
    have hR := (R_deriv hp (by linarith : 2 < (n:ℝ)) hx).continuousAt.continuousWithinAt
      (s := Ioi 0)
    have he : angularN n =ᶠ[𝓝[>] 0] SignedTangent.R n n := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hy hy'
      exact angularN_eq hn hy' (ne_of_gt hy)
    exact tendsto_nhds_unique (hc.congr' he) hR
  exact angularN_eq hn hx h

lemma mass_eq (hn : 3 < (n:ℝ)) (hx : x ∈ band n) : angularM n x = SignedTangent.R n (n-1) x / (((n:ℝ)-1)/n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hh := angular_h_mass hn hx
  rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp,SignedTangent.H,div_mul_eq_mul_div,
    div_eq_iff (q_pos hp (by linarith : 2 < (n:ℝ)-1) hx).ne',one_mul] at hh
  rw [SignedTangent.R,← hh]
  have hj := J_pos hp (by linarith : 2 < (n:ℝ)-1) hx
  field_simp

def rate (n m x : ℝ) := Rp n m x / (m/n)
def bend (n m x : ℝ) := n*((n+(m+1)*x^2)*SignedTangent.R n m x-(m+2)*x)/rad n x^2

lemma first {F : ℝ → ℝ} (hn : 0 < (n:ℝ)) (hm : 2 < m)
    (he : ∀ x ∈ band n, F x = SignedTangent.R n m x/(m/n)) (hx : x ∈ band n) :
    HasDerivAt F (rate n m x) x := by
  apply ((R_deriv hn hm hx).div_const (m/n)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact he y hy

lemma second {F : ℝ → ℝ} (hn : 0 < (n:ℝ)) (hm : 2 < m)
    (he : ∀ x ∈ band n, F x = SignedTangent.R n m x/(m/n)) (hx : x ∈ band n) :
    HasDerivAt (deriv F) (bend n m x) x := by
  have hm₀ : 0 < m := by linarith
  have hr := rad_pos hn hx
  have h := (Rp_deriv hn hm hx).div_const (m/n)
  apply (h.congr_deriv (show _ = bend n m x by unfold bend;field_simp)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (first hn hm he hy).deriv

private lemma bounds (hn : 41 ≤ (n:ℝ)) (hm : (n:ℝ)-1 ≤ m) (hu : m ≤ n)
    (hx : x ∈ band n) (hz : 0 ≤ x) (hx' : x ≤ 2.11) :
    let v := SignedTangent.R n m x/(m/n)
    1 ≤ v^2+x*v ∧ 0 < v ∧ |rate n m x| ≤ 1.1 ∧ |bend n m x| ≤ 2 := by
  have hp : 0 < (n:ℝ) := by linarith
  have hm' : 2 < m := by linarith
  have hm₀ : 0 < m := by linarith
  have hr := rad_pos hp hx
  have hj := J_pos hp hm' hx
  have hq := q_pos hp hm' hx
  have h₀ : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hv : 0 < SignedTangent.R n m x := div_pos hq hj
  have hd := div_pos hm₀ hp
  have hR : SignedTangent.R n m x ≤ SignedTangent.R n m 0 := by
    have hy (z : ℝ) (hz' : z ∈ Icc 0 x) := R_deriv hp hm'
      (show z ∈ band n from ⟨h₀.1.trans_le hz'.1,hz'.2.trans_lt hx.2⟩)
    exact antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun z h => (hy z h).continuousAt.continuousWithinAt)
      (fun z h => (hy z (interior_subset h)).differentiableAt.differentiableWithinAt)
      (fun z h => by rw [(hy z (interior_subset h)).deriv]; exact (Rp_neg hp hm'
        (show z ∈ band n from ⟨h₀.1.trans_le (interior_subset h).1,(interior_subset h).2.trans_lt hx.2⟩)).le)
      (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz) hz
  have hb : SignedTangent.R n m 0 ≤ 1.5 := by
    have h := tilted_second hp hm' h₀
    simp [B,A] at h
    have hj₀ := J_pos hp hm' h₀
    have hq₀ := q_pos hp hm' h₀
    rw [SignedTangent.R,div_le_iff₀ hj₀]
    have hm₁ : 0 < m+1 := by linarith
    field_simp at h
    by_contra! h'
    have hh := pow_lt_pow_left₀ h' (by positivity) (by norm_num : (2:ℕ) ≠ 0)
    linarith only [h,mul_lt_mul_of_pos_left hh hp,sq_nonneg (J n m 0),
      mul_le_mul_of_nonneg_right hu (sq_nonneg (J n m 0)),mul_le_mul_of_nonneg_right hn (sq_nonneg (J n m 0))]
  have hrate : |rate n m x| ≤ 1.1 := by
    have h := Rp_mono hp hm' h₀ hx hz
    rw [show Rp n m 0 = -(m/n) by simp [Rp,rad,neg_div]] at h
    rw [rate,abs_of_neg (div_neg_of_neg_of_pos (Rp_neg hp hm' hx) hd),← neg_div,div_le_iff₀ hd]
    linarith
  have hw : 0.88*n ≤ rad n x := by
    unfold rad
    linarith only [hn,mul_self_le_mul_self hz hx']
  have hbe : |bend n m x| ≤ 2 := by
    rw [bend,abs_of_nonneg (div_nonneg (mul_nonneg hp.le (sub_nonneg.mpr (R_lower hp hm' hx)))
      (sq_nonneg _)),div_le_iff₀ (sq_pos_of_pos hr)]
    have h : (m+1)*x^2*SignedTangent.R n m x ≤ (m+2)*x := by
      have hl := A_pos hp hm' hx
      have hl' : x*SignedTangent.R n m x ≤ 1 := by rw [SignedTangent.R,← mul_div_assoc,div_le_iff₀ hj];unfold A at hl;linarith
      linarith only [mul_le_mul_of_nonneg_left hl' (by positivity : 0 ≤ (m+1)*x),hz]
    linarith only [mul_le_mul_of_nonneg_left h hp.le,mul_le_mul_of_nonneg_left (hR.trans hb)
      (sq_nonneg (n:ℝ)),mul_self_le_mul_self (by positivity) hw,sq_nonneg (n:ℝ)]
  refine ⟨?_,div_pos hv hd,hrate,hbe⟩
  have h := excess_hazard hp hm' hx
  have h₁ : 1 ≤ x*SignedTangent.R n m x + rad n x/m*(SignedTangent.R n m x)^2 := by
    have hf := f_pos (m := m) hp hx
    rw [SignedTangent.R,J]
    unfold A J at h
    field_simp at h ⊢
    linarith only [h]
  have h₂ : m/n ≤ (1:ℝ) := (div_le_one hp).mpr hu
  have h₃ : rad n x ≤ n := sub_le_self _ (sq_nonneg _)
  have h₄ : rad n x/m*(m/n)^2 ≤ 1 := by
    field_simp
    exact (mul_le_mul h₃ hu hm₀.le hp.le).trans_eq (by ring)
  set v := SignedTangent.R n m x/(m/n)
  have h₅ : SignedTangent.R n m x = v*(m/n) := (div_mul_cancel₀ _ hd.ne').symm
  rw [h₅] at h₁
  have hv₀ : 0 < v := div_pos hv hd
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (mul_nonneg hz hv₀.le),
    mul_le_mul_of_nonneg_right h₄ (sq_nonneg v)]

def cut : Strip → ℝ
  | .first => 0.73
  | .second => 1.54
  | .third => 2.1

def speed (n : ℕ) (K : ℝ) := n*regularA n K/√K

lemma speed_bounds (hs : s.Covers n K) : 0 ≤ speed n K ∧ speed n K ≤ cut s := by
  have hn := hs.1
  have hn' : 0 < (n:ℝ) := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hk := zero_lt_one.trans hs.2.1
  have hp := sqrt_pos.mpr hk
  have ha := hs.bounds.2.2.2.2.2.1
  refine ⟨by unfold speed;positivity,?_⟩
  have hc : √K-1/√K ≤ cut s*(40/41) := by
    have h := hs.2.2.2
    cases s
    · have hu : √K ≤ 1.415 := by apply Real.sqrt_le_iff.mpr;norm_num [Strip.b] at h ⊢;linarith
      unfold cut
      linarith [one_div_le_one_div_of_le hp hu]
    · have hu : √K ≤ 2 := by apply Real.sqrt_le_iff.mpr;norm_num [Strip.b] at h ⊢;linarith
      unfold cut
      linarith [one_div_le_one_div_of_le hp hu]
    · have hu : √K ≤ 2.45 := by apply Real.sqrt_le_iff.mpr;norm_num [Strip.b] at h ⊢;linarith
      unfold cut
      linarith [one_div_le_one_div_of_le hp hu]
  have hcut : 0 < cut s := by cases s <;> norm_num [cut]
  have he : speed n K = ((n:ℝ)/(n-1))*(√K-1/√K) := by
    unfold speed regularA
    field_simp
    rw [sq_sqrt hk.le]
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left hc (by positivity))
  field_simp
  linarith

open Slope
local notation "J₀" => Icc (0:ℝ) 1

lemma axis_deriv (T : ℝ) : HasDerivAt (axis n K) (speed n K) T := by
  exact ((hasDerivAt_id' T).const_mul (speed n K)).congr_deriv (mul_one _)

private lemma estimates (hs : s.Covers n K) (hm : (n:ℝ)-1 ≤ m) (hu : m ≤ n)
    {F : ℝ → ℝ} (he : ∀ x ∈ band n, F x = SignedTangent.R n m x/(m/n)) :
    Lower (fun t => F (axis n K t)) (row s).m (1.1*(row s).b) ∧
    (∀ x ∈ J₀, ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (fun t => F (axis n K t)) u) ∧
    (∀ x ∈ J₀, DifferentiableAt ℝ (deriv (fun t => F (axis n K t))) x ∧
      |deriv (deriv (fun t => F (axis n K t))) x| ≤ 2*(row s).b^2) ∧
    One (fun t => deriv F (axis n K t)) 1.1 (2*(row s).b) := by
  have hn := hs.1
  have hp : 0 < (n:ℝ) := by linarith
  have hm' : 2 < m := by linarith
  obtain ⟨h₁,h₂⟩ := speed_bounds hs
  have ht : cut s ≤ (row s).b ∧ cut s ≤ 2.11 ∧ 0 < (row s).m ∧
      (row s).m^2 + cut s*(row s).m < 1 := by cases s <;> norm_num [cut,row]
  have hb := h₂.trans ht.1
  have haxis (x : ℝ) (hx : x ∈ J₀) : 0 ≤ axis n K x ∧ axis n K x ≤ cut s :=
    ⟨mul_nonneg h₁ hx.1,(mul_le_of_le_one_right h₁ hx.2).trans h₂⟩
  let f := fun t => F (axis n K t)
  have hf (x : ℝ) (hx : axis n K x ∈ band n) :
      HasDerivAt f (rate n m (axis n K x)*speed n K) x :=
    (first hp hm' he hx).comp x (axis_deriv x)
  have hdf (x : ℝ) (hx : x ∈ J₀) := (second hp hm' he (axis_band hs hx).2).comp x (axis_deriv x)
  have hnbr (x : ℝ) (hx : x ∈ J₀) : ∀ᶠ u in 𝓝 x, axis n K u ∈ band n :=
    (axis_deriv x).continuousAt.eventually (isOpen_Ioo.mem_nhds (axis_band hs hx).2)
  have h₀ (x : ℝ) (hx : x ∈ J₀) := bounds hn hm hu (axis_band hs hx).2 (haxis x hx).1
    ((haxis x hx).2.trans ht.2.1)
  have hv (x : ℝ) (hx : x ∈ J₀) :
      |bend n m (axis n K x)*speed n K| ≤ 2*(row s).b := by
    rw [abs_mul,abs_of_nonneg h₁]
    exact mul_le_mul (h₀ x hx).2.2.2 hb h₁ (by norm_num)
  refine ⟨⟨ht.2.2.1,?_,fun x hx => (hf x (axis_band hs hx).2).differentiableAt,?_⟩,
    fun x hx => (hnbr x hx).mono fun u hu => (hf u hu).differentiableAt,?_,
    ⟨?_,fun x hx => (hdf x hx).differentiableAt,?_⟩⟩
  · intro x hx
    rw [he _ (axis_band hs hx).2]
    by_contra! h
    obtain ⟨ha,hb⟩ := haxis x hx
    obtain ⟨hl,hp,_⟩ := h₀ x hx
    exact ht.2.2.2.not_ge (hl.trans (add_le_add (pow_le_pow_left₀ hp.le h.le 2)
      (mul_le_mul hb h.le hp.le (ha.trans hb))))
  · intro x hx
    change |deriv f x| ≤ _
    rw [(hf x (axis_band hs hx).2).deriv,abs_mul,abs_of_nonneg h₁]
    exact mul_le_mul (h₀ x hx).2.2.1 hb h₁ (by norm_num)
  · intro x hx
    have he' : deriv f =ᶠ[𝓝 x] fun u => deriv F (axis n K u)*speed n K := by
      filter_upwards [hnbr x hx] with u hu
      rw [(hf u hu).deriv,(first hp hm' he hu).deriv]
    have hg := ((hdf x hx).mul_const (speed n K)).congr_of_eventuallyEq he'
    refine ⟨hg.differentiableAt,?_⟩
    change |deriv (deriv f) x| ≤ _
    rw [hg.deriv,abs_mul,abs_of_nonneg h₁,pow_two,← mul_assoc]
    exact mul_le_mul (hv x hx) hb h₁ (by have := h₁.trans hb;positivity)
  · intro x hx
    rw [(first hp hm' he (axis_band hs hx).2).deriv]
    exact (h₀ x hx).2.2.1
  intro x hx
  change |deriv (deriv F ∘ axis n K) x| ≤ _
  rw [(hdf x hx).deriv]
  exact hv x hx

theorem mass (hs : s.Covers n K) : MassTest s n K := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := estimates hs le_rfl (by linarith) (fun _ => mass_eq hn)
  have he (x : ℝ) (hx : x ∈ band n) : angularN n x = SignedTangent.R n n x / ((n:ℝ)/n) := by
    rw [div_self hp.ne',div_one,retained_eq hn hx]
  exact ⟨h₁,h₂,h₃,(estimates hs (by linarith) le_rfl he).1,h₄⟩

end SphericalCovering.AngularLoss.Exterior.Axis
