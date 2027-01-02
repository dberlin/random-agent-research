module

public import AxisCoefficients
public import AxisCombine

@[expose] public section

noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.Axis
open Real SignedTangent Set Filter Topology Slope

variable {n : ℕ} {s : Strip} {K T x : ℝ}

def flux (n m x : ℝ) := J n m x/q n m x

def Z (n : ℕ) (x : ℝ) := angularN n x/angularM n x

def E (n : ℕ) (x : ℝ) := logRate n (n-1) x - logRate n n x

def W (n : ℕ) (x : ℝ) := ric n (n-1) x (logRate n (n-1) x) - ric n n x (logRate n n x)

def A₀ (n : ℕ) (x : ℝ) := 1-1/(n:ℝ)-logRate n (n-1) x * flux n n x

def F₀ (n : ℕ) (x : ℝ) := flux n n x * (ric n (n-1) x (logRate n (n-1) x) +
  logRate n (n-1) x * logRate n n x)

private lemma flux_deriv {m : ℝ} (hn : 0 < (n:ℝ)) (hm : 2 < m) (hx : x ∈ band n) :
    HasDerivAt (flux n m) (flux n m x * logRate n m x) x := by
  have hr := rad_pos hn hx
  have hq := q_pos hn hm hx
  have hm₀ : 0 < m := by linarith
  refine ((J_deriv hn hm hx).div (q_deriv n x hm) hq.ne').congr_deriv ?_
  unfold flux logRate J
  field_simp
  ring

private lemma Z_eq (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    Z n x = ((1-1/(n:ℝ))*flux n (n-1) x)/flux n n x := by
  have hp : 0 < (n:ℝ) := by linarith
  rw [Z,retained_eq hn hx,mass_eq hn hx,show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp]
  unfold flux SignedTangent.R
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private lemma flux_pos {m : ℝ} (hn : 0 < (n:ℝ)) (hm : 2 < m) (hx : x ∈ band n) :
    0 < flux n m x := div_pos (J_pos hn hm hx) (q_pos hn hm hx)

private lemma Z_pos (hn : 3 < (n:ℝ)) (hx : x ∈ band n) : 0 < Z n x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hd : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  rw [Z_eq hn hx]
  exact div_pos (mul_pos hd (flux_pos hp (by linarith) hx)) (flux_pos hp (by linarith) hx)

private lemma Z_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    HasDerivAt (Z n) (E n x * Z n x) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hg := flux_pos hp (by linarith : 2 < (n:ℝ)) hx
  have hf := ((flux_deriv hp (by linarith : 2 < (n:ℝ)-1) hx).const_mul (1-1/(n:ℝ))).div
    (flux_deriv hp (by linarith : 2 < (n:ℝ)) hx) hg.ne'
  apply (hf.congr_of_eventuallyEq (show Z n =ᶠ[𝓝 x] _ from ?_)).congr_deriv
  · rw [Z_eq hn hx,E]
    field_simp
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact Z_eq hn hy

private lemma root_eq (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    tangentRoot n K x = √K*(flux n (n-1) x - x*Z n x) := by
  have hp : 0 < (n:ℝ) := by linarith
  rw [tangentRoot,L_formula,Z_eq hn hx,show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp]
  unfold flux SignedTangent.H SignedTangent.R
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

private lemma root_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    HasDerivAt (tangentRoot n K) (√K*(flux n (n-1) x*logRate n (n-1) x-
      (Z n x + x*(E n x*Z n x)))) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hf := ((flux_deriv hp (by linarith : 2 < (n:ℝ)-1) hx).sub
    ((hasDerivAt_id' x).mul (Z_deriv hn hx))).const_mul (√K)
  apply (hf.congr_deriv (by rw [one_mul])).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact root_eq hn hy

private lemma speed_eq (hs : s.Covers n K) : (1-1/(n:ℝ))*speed n K*√K = K-1 := by
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  have hd : 0 < (n:ℝ)-1 := by linarith [hs.1]
  have hr := sqrt_pos.mpr (zero_lt_one.trans hs.2.1)
  unfold speed regularA
  field_simp

lemma response_eq (hs : s.Covers n K) (hx : axis n K T ∈ band n) :
    response n K T = A₀ n (axis n K T) + √K*T*E n (axis n K T) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hk := zero_lt_one.trans hs.2.1
  have hr := sqrt_pos.mpr hk
  let x := axis n K T
  have hz := Z_pos hn hx
  have he : Z n x*flux n n x = (1-1/(n:ℝ))*flux n (n-1) x := by
    rw [Z_eq hn hx,div_mul_cancel₀ _ (flux_pos hp (by linarith) hx).ne']
  have hx' : (1-1/(n:ℝ))*√K*x = (K-1)*T := by
    change (1-1/(n:ℝ))*√K*(speed n K*T) = _
    rw [← speed_eq hs]
    ring
  change (T*deriv (Z n) x-(1-1/(n:ℝ))*deriv (tangentRoot n K) x)/(√K*Z n x) = _
  rw [(Z_deriv hn hx).deriv,(root_deriv hn hx).deriv,div_eq_iff (mul_pos hr hz).ne',A₀]
  change _ = (_ + √K*T*E n x)*(√K*Z n x)
  have hsq := sq_sqrt hk.le
  dsimp only [x] at *
  linarith only [congrArg (fun y => √K*logRate n (n-1) (axis n K T)*y) he,
    congrArg (fun y => E n (axis n K T)*Z n (axis n K T)*y) hx',
    congrArg (fun y => T*E n (axis n K T)*Z n (axis n K T)*y) hsq]

lemma D_deriv (hs : s.Covers n K) (hx : axis n K T ∈ band n) :
    let x := axis n K T
    HasDerivAt (response n K) (-speed n K*F₀ n x+√K*E n x+√K*T*speed n K*W n x) T := by
  intro x
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have h := logRate_deriv hp (by linarith : 2 < (n:ℝ)-1) hx
  have hg := flux_deriv hp (by linarith : 2 < (n:ℝ)) hx
  have ha : HasDerivAt (A₀ n) (-F₀ n x) x := by
    refine ((h.mul hg).const_sub (1-1/(n:ℝ))).congr_deriv ?_
    unfold F₀ x
    ring
  have he : HasDerivAt (E n) (W n x) x := h.sub (logRate_deriv hp (by linarith) hx)
  have hf := (ha.comp T (axis_deriv T)).add
    (((hasDerivAt_id' T).const_mul (√K)).mul (he.comp T (axis_deriv T)))
  apply (hf.congr_of_eventuallyEq (show response n K =ᶠ[𝓝 T] _ from ?_)).congr_deriv
  · change -F₀ n x*speed n K+(√K*1*E n x+√K*T*(W n x*speed n K)) = _
    ring
  filter_upwards [(axis_deriv T).continuousAt.eventually (isOpen_Ioo.mem_nhds hx)] with u hu
  exact response_eq hs hu

lemma m_deriv (hs : s.Covers n K) (hx : axis n K T ∈ band n) :
    HasDerivAt (excess n K) (Z n (axis n K T)*(1+speed n K*√K*response n K T)) T := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hr := sqrt_pos.mpr (zero_lt_one.trans hs.2.1)
  have hz := Z_pos hn hx
  have h : excess n K = fun t => t*Z n (axis n K t)-(1-1/(n:ℝ))*tangentRoot n K (axis n K t) := by
    ext t
    rw [excess,N,M,column,Z,mul_div_assoc]
  have hu := (Z_deriv hn hx).differentiableAt.hasDerivAt
  have hv := (root_deriv (K := K) hn hx).differentiableAt.hasDerivAt
  rw [h]
  refine (((hasDerivAt_id' T).mul (hu.comp T (axis_deriv T))).sub
    ((hv.comp T (axis_deriv T)).const_mul (1-1/(n:ℝ)))).congr_deriv ?_
  simp only [Function.comp_apply]
  change _ = Z n (axis n K T)*(1+speed n K*√K*((T*deriv (Z n) (axis n K T)-
    (1-1/(n:ℝ))*deriv (tangentRoot n K) (axis n K T))/(√K*Z n (axis n K T))))
  field_simp
  ring

lemma m_deriv₂ (hs : s.Covers n K) (hx : axis n K T ∈ band n) :
    let x := axis n K T
    let b := speed n K
    HasDerivAt (deriv (excess n K)) (b*E n x*Z n x*(1+b*√K*response n K T)+
      Z n x*b*√K*deriv (response n K) T) T := by
  intro x b
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hf := ((Z_deriv hn hx).comp T (axis_deriv T)).mul
    ((((D_deriv hs hx).differentiableAt.hasDerivAt).const_mul (b*√K)).const_add 1)
  apply (hf.congr_of_eventuallyEq (show deriv (excess n K) =ᶠ[𝓝 T] _ from ?_)).congr_deriv
  · simp only [Function.comp_apply,x,b]
    ring
  filter_upwards [(axis_deriv T).continuousAt.eventually (isOpen_Ioo.mem_nhds hx)] with u hu
  exact (m_deriv hs hu).deriv

lemma column_deriv (hs : s.Covers n K) (hx : axis n K T ∈ band n) :
    let x := axis n K T
    HasDerivAt (column n K) (speed n K*√K*Z n x/(1-1/(n:ℝ))*(T/√K*E n x-response n K T)) T := by
  intro x
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hr := sqrt_pos.mpr (zero_lt_one.trans hs.2.1)
  have hz := Z_pos hn hx
  have hd : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  have hv := (root_deriv (K := K) hn hx).differentiableAt.hasDerivAt
  refine (hv.comp T (axis_deriv T)).congr_deriv ?_
  change _ = speed n K*√K*Z n x/(1-1/(n:ℝ))*(T/√K*E n x-((T*deriv (Z n) x-
    (1-1/(n:ℝ))*deriv (tangentRoot n K) x)/(√K*Z n x)))
  unfold x
  rw [(Z_deriv hn hx).deriv]
  have hd' : 0 < (n:ℝ)-1 := by linarith
  field_simp
  ring

local notation "I₀" => Icc (0:ℝ) 1

private lemma flux_eq {m : ℝ} (hn : 0 < (n:ℝ)) (hm : 2 < m) (hx : x ∈ band n) :
    m*x+rad n x*logRate n m x = m*flux n m x := by
  rw [logRate_flux hn hm hx,flux,mul_div_assoc]

private lemma scalar (hs : s.Covers n K) (hT : T ∈ I₀) :
    (row s).md ≤ deriv (excess n K) T ∧
    |deriv (deriv (excess n K)) T| ≤ (row s).mdd ∧
    |response n K T| ≤ (row s).D ∧ |deriv (response n K) T| ≤ (row s).Dd ∧
    |deriv (column n K) T| ≤ (row s).ld ∧ deriv (column n K) T ≤ 0 := by
  obtain ⟨hx₀,hx⟩ := axis_band hs hT
  obtain ⟨hb₀,hb⟩ := speed_bounds hs
  have hx₁ : axis n K T ≤ 2.1 :=
    (mul_le_of_le_one_right hb₀ hT.2).trans (hb.trans (by cases s <;> norm_num [cut]))
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hj := flux_pos hp (by linarith : 2 < (n:ℝ)) hx
  have hm := flux_eq hp (by linarith : 2 < (n:ℝ)-1) hx
  have hg := flux_eq hp (by linarith : 2 < (n:ℝ)) hx
  have hz : ((n:ℝ)-1)*flux n (n-1) (axis n K T) / ((n:ℝ)*flux n n (axis n K T)) =
      Z n (axis n K T) := by
    rw [Z_eq hn hx]
    field_simp
  have h := Certificate.estimates hs.1 hx hx₀ hx₁
  dsimp only at h
  rw [hm,hg,hz,mul_div_cancel_left₀ _ hp.ne'] at h
  obtain ⟨e₁,e₂,e₃,w₁,w₂,f₁,f₂,a₁,a₂,z₁,z₂⟩ := h
  rw [(m_deriv hs hx).deriv,(m_deriv₂ hs hx).deriv,(column_deriv hs hx).deriv,
    (D_deriv hs hx).deriv,response_eq hs hx]
  exact combine (E := E n (axis n K T)) (W := W n (axis n K T))
    (F := F₀ n (axis n K T)) (A := A₀ n (axis n K T)) (Z := Z n (axis n K T))
    hs rfl (show speed n K = _ from rfl) hT rfl hx₀ hx₁
    ⟨e₁,e₂⟩ e₃ ⟨w₁,w₂⟩ ⟨f₁,f₂⟩ ⟨a₁,a₂⟩ ⟨z₁,z₂⟩

private lemma initial (hs : s.Covers n K) : column n K 0 ≤ 3 := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hm : 2 < (n:ℝ)-1 := by linarith
  have hd : 0 < (n:ℝ)-1 := by linarith
  have hx : (0:ℝ) ∈ band n := ⟨by linarith [sqrt_pos.mpr hp],sqrt_pos.mpr hp⟩
  have hq := q_pos hp hm hx
  have hj := J_pos hp hm hx
  have h : flux n (n-1) 0 ≤ 1.1 := by
    rw [flux,div_le_iff₀ hq]
    have hv := excess_hazard hp hm hx
    simp only [SignedTangent.A,zero_mul,sub_zero] at hv
    have he : ((n:ℝ)-1)*J n (n-1) 0 = n*SignedTangent.f n (n-1) 0 := by
      rw [J,mul_div_cancel₀ _ hd.ne']
      simp [rad]
    by_contra! hl
    have hh := pow_lt_pow_left₀ hl (by positivity) (by norm_num : (2:ℕ) ≠ 0)
    linarith only [mul_le_mul_of_nonneg_left hv hp.le,congrArg (· * J n (n-1) 0) he,
      mul_lt_mul_of_pos_left hh hd,mul_le_mul_of_nonneg_right hs.1 (sq_nonneg (q n (n-1) 0)),
      sq_nonneg (q n (n-1) 0)]
  have hK : √K ≤ 2.45 := Real.sqrt_le_iff.mpr ⟨by norm_num,
    hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])⟩
  rw [column,show axis n K 0 = 0 by simp [axis],root_eq hn hx,zero_mul,sub_zero]
  exact (mul_le_mul hK h (flux_pos hp hm hx).le (by norm_num)).trans (by norm_num)

theorem response_test (hs : s.Covers n K) :
    Response s (excess n K) (response n K) (column n K) := by
  have md (T : ℝ) (hT : T ∈ I₀) := (m_deriv hs (axis_band hs hT).2).differentiableAt
  have ld (T : ℝ) (hT : T ∈ I₀) := (column_deriv hs (axis_band hs hT).2).differentiableAt
  have hcol : AntitoneOn (column n K) I₀ := antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    (fun t ht => (ld t ht).continuousAt.continuousWithinAt)
    (fun t ht => (ld t (interior_subset ht)).differentiableWithinAt)
    (fun _ ht => (scalar hs (interior_subset ht)).2.2.2.2.2)
  refine ⟨md,fun _ ht => (scalar hs ht).1,
    fun _ ht => (m_deriv₂ hs (axis_band hs ht).2).differentiableAt,
    fun _ ht => (scalar hs ht).2.1,
    ⟨fun _ ht => (scalar hs ht).2.2.1,fun _ ht => (D_deriv hs (axis_band hs ht).2).differentiableAt,
      fun _ ht => (scalar hs ht).2.2.2.1⟩,
    ⟨?_,ld,fun _ ht => (scalar hs ht).2.2.2.2.1⟩⟩
  intro T ht
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < column n K T := mul_pos (sqrt_pos.mpr (zero_lt_one.trans hs.2.1))
    (SignedTangent.L_pos hn (axis_band hs ht).2)
  rw [abs_of_pos hp]
  exact (hcol (left_mem_Icc.mpr zero_le_one) ht ht.1).trans (initial hs)

/-- Clipping strictly outside the entire calibration interval preserves
both endpoint derivatives while giving a continuous profile on all of ℝ. -/
def extend (n : ℕ) (K T : ℝ) := response n K (max (-2) (min 2 T))

theorem extend_continuous (hs : s.Covers n K) : Continuous (extend n K) := by
  have hclip : Continuous (fun t : ℝ => max (-2) (min 2 t)) := by fun_prop
  apply continuous_iff_continuousAt.mpr
  intro t
  have hu : |max (-2) (min 2 t)| ≤ 2 :=
    abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨hb₀,hb⟩ := speed_bounds hs
  have hv : |axis n K (max (-2) (min 2 t))| ≤ 4.2 := by
    change |speed n K*max (-2) (min 2 t)| ≤ 4.2
    rw [abs_mul,abs_of_nonneg hb₀]
    exact (mul_le_mul (hb.trans (by cases s <;> norm_num [cut] : cut s ≤ 2.1))
      hu (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hn : 4.2 < √(n:ℝ) := Real.lt_sqrt_of_sq_lt (by linarith [hs.1])
  have hx : axis n K (max (-2) (min 2 t)) ∈ band n := abs_lt.mp (hv.trans_lt hn)
  exact (D_deriv hs hx).continuousAt.comp (f := fun t : ℝ => max (-2) (min 2 t)) hclip.continuousAt

private lemma extend_near (hT : T ∈ I₀) :
    extend n K =ᶠ[𝓝 T] response n K := by
  filter_upwards [Ioo_mem_nhds (by linarith [hT.1] : -2 < T) (by linarith [hT.2] : T < 2)]
    with u hu
  rw [extend,min_eq_right hu.2.le,max_eq_right hu.1.le]

theorem extend_eq (_hs : s.Covers n K) (hT : T ∈ I₀) : extend n K T = response n K T :=
  (extend_near hT).eq_of_nhds

theorem extend_test (hs : s.Covers n K) :
    Response s (excess n K) (extend n K) (column n K) := by
  have h := response_test hs
  refine { h with dBound := ⟨?_,?_,?_⟩ }
  · intro t ht
    rw [extend_eq hs ht]
    exact h.dBound.val t ht
  · exact fun t ht => (h.dBound.diff t ht).congr_of_eventuallyEq (extend_near ht)
  intro t ht
  rw [(extend_near (n := n) (K := K) ht).deriv_eq]
  exact h.dBound.slope t ht

end SphericalCovering.AngularLoss.Exterior.Axis
