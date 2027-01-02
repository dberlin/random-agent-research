module

public import ExteriorC16Substitution
public import ExteriorJet

@[expose] public section

/-! Equation-defect bounds for the three seeds of the mixed recurrence.
The slope in the transverse direction is checked by a separate equation,
not by dividing the diagonal derivative by the speed. -/
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Seed
open Real SignedTangent ConeTransfer Set Filter Topology Diagonal AxisPolynomial

local notation "I" => Icc (0:ℝ) 1
local notation "ε" => (1/10^22 : ℝ)

variable {U t a b c T : ℝ} {f p q : ℝ → ℝ}

private def fence (T : ℝ) := (1+T^2)^5 * ((170 + 2*T)*ε)

private def fenceRate (T : ℝ) :=
  10*T*(1+T^2)^4*((170 + 2*T)*ε) + (1+T^2)^5*(2*ε)

private lemma fence_deriv (T : ℝ) : HasDerivAt fence (fenceRate T) T := by
  have h := hasDerivAt_id' T
  refine (((((h.pow 2).const_add 1).pow 5)).fun_mul
    (((h.const_mul 2).const_add 170).mul_const ε)).congr_deriv ?_
  simp only [fenceRate, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma fence_bounds (hT : T ∈ I) :
    0 ≤ fence T ∧ fence T ≤ 5600*ε ∧ 5*T*fence T + 2*ε ≤ fenceRate T := by
  have h := hT.1
  have hu : 1+T^2 ≤ 2 := by nlinarith [hT.2]
  have hl : 1 ≤ (1+T^2)^5 := one_le_pow₀ (by nlinarith [sq_nonneg T])
  unfold fence fenceRate
  refine ⟨by positivity,?_,add_le_add ?_ (le_mul_of_one_le_left (by norm_num) hl)⟩
  · exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hu 5)
      (mul_le_mul_of_nonneg_right (show 170+2*T ≤ 172 by linarith [hT.2]) (by norm_num : 0 ≤ ε))
      (by positivity) (by norm_num)).trans (by norm_num)
  rw [pow_succ _ 4]
  linarith only [mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 5*T*(1+T^2)^4*((170+2*T)*ε) by positivity)]

private lemma upper {g v s : ℝ → ℝ} (hs : ∀ T ∈ I, 0.892 ≤ s T) (ha : a ≤ 4.41)
    (hg : ∀ T ∈ I, HasDerivAt g (v T) T) (h₀ : g 0 ≤ 170*ε)
    (hr : ∀ T ∈ I, s T*v T - a*T*g T ≤ ε) (hT : T ∈ I) : g T ≤ fence T := by
  refine image_le_of_deriv_right_lt_deriv_boundary (f' := v)
    (fun x h => (hg x h).continuousAt.continuousWithinAt)
    (fun x h => (hg x ⟨h.1,h.2.le⟩).hasDerivWithinAt)
    (by simpa [fence] using h₀) fence_deriv ?_ hT
  intro x hx he
  have hx' : x ∈ I := ⟨hx.1,hx.2.le⟩
  obtain ⟨h₁,_,h₂⟩ := fence_bounds hx'
  have hp := mul_nonneg hx.1 h₁
  have hd := hr x hx'
  rw [he] at hd
  apply lt_of_mul_lt_mul_left _ (by linarith [hs x hx'] : 0 ≤ s x)
  have hb := mul_le_mul_of_nonneg_right (hs x hx') (show 0 ≤ fenceRate x by linarith only [hp,h₂])
  linarith only [hb,h₂,hp,hd,mul_le_mul_of_nonneg_right ha hp]

/-- A scalar initial error of `1.7e-20` is sufficient over the entire axis. -/
theorem barrier {g v s : ℝ → ℝ} (hs : ∀ T ∈ I, 0.892 ≤ s T) (ha : a ≤ 4.41)
    (hg : ∀ T ∈ I, HasDerivAt g (v T) T) (h₀ : |g 0| ≤ 170*ε)
    (hr : ∀ T ∈ I, |s T*v T - a*T*g T| ≤ ε) (hT : T ∈ I) : |g T| ≤ 5600*ε := by
  refine le_trans (abs_le.mpr ⟨?_,upper hs ha hg (le_of_abs_le h₀)
    (fun x hx => le_of_abs_le (hr x hx)) hT⟩) (fence_bounds hT).2.1
  apply neg_le.mp
  refine upper (g := fun x => -g x) (v := fun x => -v x) hs ha
    (fun x hx => (hg x hx).neg) (neg_le.mp (abs_le.mp h₀).1) ?_ hT
  intro x hx
  linarith only [(abs_le.mp (hr x hx)).1]

/-- Coefficient of both derivative equations and negative of its derivative. -/
def weight (t U T : ℝ) := 1-t*U^2*T^2
def drift (t U T : ℝ) := 2*t*U^2*T

private lemma geometry (ht : t ∈ Icc (0:ℝ) (1/41)) (hU : U ∈ Icc (0:ℝ) 2.1)
    (hT : T ∈ I) : 0.892 ≤ weight t U T ∧ |drift t U T| ≤ 0.22 := by
  have h := ht.1
  have h' := hT.1
  have ha := mul_le_mul ht.2 (pow_le_pow_left₀ hU.1 hU.2 2) (sq_nonneg _) (by norm_num)
  unfold weight drift
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*t*U^2*T)]
  constructor
  · linarith only [mul_le_mul ha (pow_le_pow_left₀ hT.1 hT.2 2) (sq_nonneg _) (by norm_num)]
  linarith only [mul_le_mul ha hT.2 hT.1 (by norm_num)]

private lemma rate_bound {w z e : ℝ} (hw : 0.892 ≤ w) (ha : |a| ≤ 4.41)
    (hT : T ∈ I) (he : |e| ≤ 5600*ε) (hr : |w*z-a*T*e| ≤ ε) : |z| ≤ 30000*ε := by
  have h := abs_sub_abs_le_abs_sub (w*z) (a*T*e)
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hT.1,abs_of_nonneg (by linarith : 0 ≤ w)] at h
  have hu := mul_le_mul (mul_le_mul ha hT.2 hT.1 (by norm_num)) he (abs_nonneg _) (by norm_num)
  linarith only [h.trans hr,hu,mul_le_mul_of_nonneg_right hw (abs_nonneg z)]

private lemma second_bound {w d z e v y : ℝ} (hw : 0.892 ≤ w) (hd : |d| ≤ 0.22)
    (ha : |a| ≤ 4.41) (hT : T ∈ I) (he : |e| ≤ 5600*ε) (hv : |v| ≤ 30000*ε)
    (hz : |z| ≤ 30000*ε) (hr : |w*y-(d*z+a*(e+T*v))| ≤ ε) : |y| ≤ 200000*ε := by
  have h := (abs_sub_abs_le_abs_sub (w*y) (d*z+a*(e+T*v))).trans hr
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ w)] at h
  have hm := abs_add_le (d*z) (a*(e+T*v))
  rw [abs_mul,abs_mul] at hm
  have hl := abs_add_le e (T*v)
  rw [abs_mul,abs_of_nonneg hT.1] at hl
  have hk := hl.trans (add_le_add he (mul_le_mul hT.2 hv (abs_nonneg _) (by norm_num)))
  linarith only [h,hm,mul_le_mul hd hz (abs_nonneg _) (by norm_num),
    mul_le_mul ha hk (abs_nonneg _) (by norm_num),mul_le_mul_of_nonneg_right hw (abs_nonneg y)]

/-- The two channels use `(a,b) = (c*U^2,b*U)` and `(c*U,b)`, respectively. -/
def residual (t U a b : ℝ) (p q : ℝ → ℝ) (T : ℝ) :=
  weight t U T*q T - a*T*p T + b

def dResidual (t U a : ℝ) (p q : ℝ → ℝ) (T : ℝ) :=
  weight t U T*deriv q T - (drift t U T*q T + a*(p T + T*deriv p T))

structure Channel (t U a b : ℝ) (p q : ℝ → ℝ) : Prop where
  value : ∀ T ∈ I, |residual t U a b p q T| ≤ ε
  rate : ∀ T ∈ I, |dResidual t U a p q T| ≤ ε

/-- `p` approximates the diagonal value and `q` the independent partial derivative. -/
structure Defects (t U c b : ℝ) (p q : ℝ → ℝ) : Prop where
  regular : ∀ T ∈ I, DifferentiableAt ℝ p T
  diagonal : Channel t U (c*U^2) (b*U) p (deriv p)
  transverse : Channel t U (c*U) b p q

variable {n : ℕ} {K x : ℝ} {s : Strip}

def Equation (n : ℕ) (c b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ band n, DifferentiableAt ℝ f x ∧ (1-x^2/(n:ℝ))*deriv f x = c*x*f x-b

private lemma R_equation {m : ℝ} (hn : 0 < (n:ℝ)) (hm : 2 < m)
    (he : ∀ x ∈ band n, f x = SignedTangent.R n m x/(m/n)) :
    Equation n (m/n) 1 f := by
  intro x hx
  have hh := Axis.first hn hm he hx
  refine ⟨hh.differentiableAt,?_⟩
  have hm' : 0 < m := by linarith
  have hr := rad_pos hn hx
  rw [hh.deriv,he x hx,Axis.rate,Rp]
  unfold rad at hr ⊢
  field_simp

lemma mass_equation (hn : 3 < (n:ℝ)) : Equation n (1-1/(n:ℝ)) 1 (angularM n) := by
  have hp : 0 < (n:ℝ) := by linarith
  rw [show 1-1/(n:ℝ) = ((n:ℝ)-1)/n by field_simp]
  exact R_equation hp (by linarith) (fun _ => Axis.mass_eq hn)

lemma retained_equation (hn : 3 < (n:ℝ)) : Equation n 1 1 (angularN n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have he (x : ℝ) (hx : x ∈ band n) :
      angularN n x = SignedTangent.R n n x/((n:ℝ)/n) := by
    rw [div_self hp.ne',div_one,Axis.retained_eq hn hx]
  simpa only [div_self hp.ne'] using R_equation hp (by linarith) he

lemma G_deriv (hn : 3 < (n:ℝ)) (hx : x ∈ band n) : HasDerivAt (angularG₀ n) (Gx n x) x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hv : 0 < 1-x^2/(n:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hx)))
  have h : HasDerivAt (fun u : ℝ => 1-u^2/(n:ℝ)) (-(2*x)/n) x := by
    refine ((((hasDerivAt_id' x).pow 2).div_const (n:ℝ)).const_sub 1).congr_deriv ?_
    norm_num
    ring
  refine (h.rpow_const (p := -((n:ℝ)-1)/2) (.inl hv.ne')).congr_deriv ?_
  unfold Gx
  ring

lemma G_equation (hn : 3 < (n:ℝ)) : Equation n (1-1/(n:ℝ)) 0 (angularG₀ n) := by
  intro x hx
  have hp : 0 < (n:ℝ) := by linarith
  have hv : 0 < 1-x^2/(n:ℝ) := sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hx)))
  refine ⟨(G_deriv hn hx).differentiableAt,?_⟩
  rw [(G_deriv hn hx).deriv,Gx,angularG₀,Real.rpow_sub_one hv.ne']
  generalize 1-x^2/(n:ℝ) = z at hv ⊢
  field_simp
  ring

private lemma weight_deriv (t U T : ℝ) : HasDerivAt (weight t U) (-drift t U T) T := by
  refine ((((hasDerivAt_id' T).pow 2).const_mul (t*U^2)).const_sub 1).congr_deriv ?_
  norm_num [drift]
  ring

lemma residual_deriv (t U a b : ℝ) (hp : DifferentiableAt ℝ p T)
    (hq : DifferentiableAt ℝ q T) :
    HasDerivAt (residual t U a b p q) (dResidual t U a p q T) T := by
  have hv := (weight_deriv t U T).fun_mul hq.hasDerivAt
  have hw := ((hasDerivAt_id' T).const_mul a).fun_mul hp.hasDerivAt
  refine ((hv.sub hw).add_const b).congr_deriv ?_
  unfold dResidual
  ring

private lemma exact_channel (hw : 0 < weight t U T) (hp : DifferentiableAt ℝ p T)
    (he : ∀ᶠ y in 𝓝 T, weight t U y*q y = a*y*p y-b) :
    DifferentiableAt ℝ q T ∧ residual t U a b p q T = 0 ∧ dResidual t U a p q T = 0 := by
  have h₁ := weight_deriv t U T
  have h₂ := ((((hasDerivAt_id' T).const_mul a).fun_mul hp.hasDerivAt).sub_const b)
  have hq : DifferentiableAt ℝ q T := by
    apply ((h₂.fun_div h₁ hw.ne').congr_of_eventuallyEq (f₁ := q) ?_).differentiableAt
    filter_upwards [he,h₁.continuousAt.eventually (lt_mem_nhds hw)] with y hy hw'
    exact (eq_div_iff (ne_of_gt hw')).mpr ((mul_comm _ _).trans hy)
  refine ⟨hq,by unfold residual;rw [he.self_of_nhds];ring,?_⟩
  have h := (h₁.fun_mul hq.hasDerivAt).unique (h₂.congr_of_eventuallyEq he)
  unfold dResidual
  linarith only [h]

/-- Pointwise smoothness and exact differentiated equations, valid also at the endpoints. -/
theorem Equation.jets (hf : Equation n c b f) (hs : s.Covers n K) (hT : T ∈ I) :
    let U := Axis.speed n K
    let t := 1/(n:ℝ)
    let F := f ∘ axis n K
    let X := deriv f ∘ axis n K
    DifferentiableAt ℝ F T ∧
    (DifferentiableAt ℝ (deriv F) T ∧ residual t U (c*U^2) (b*U) F (deriv F) T = 0 ∧
      dResidual t U (c*U^2) F (deriv F) T = 0) ∧
    (DifferentiableAt ℝ X T ∧ residual t U (c*U) b F X T = 0 ∧ dResidual t U (c*U) F X T = 0) := by
  let U := Axis.speed n K
  let t := 1/(n:ℝ)
  let F := f ∘ axis n K
  let X := deriv f ∘ axis n K
  have hx := (axis_band hs hT).2
  have hp : 0 < (n:ℝ) := by linarith [hs.1]
  have hw' (y : ℝ) : weight t U y = 1-axis n K y^2/(n:ℝ) := by
    change 1-(1/(n:ℝ))*U^2*y^2 = 1-(U*y)^2/(n:ℝ)
    ring
  have hw : 0 < weight t U T := by
    rw [hw']
    exact sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hx)))
  have hnear : ∀ᶠ y in 𝓝 T, axis n K y ∈ band n :=
    (Axis.axis_deriv T).continuousAt.eventually (isOpen_Ioo.mem_nhds hx)
  have hF : DifferentiableAt ℝ F T := (hf _ hx).1.comp T (Axis.axis_deriv T).differentiableAt
  have he : ∀ᶠ y in 𝓝 T, weight t U y*X y = c*U*y*F y-b := by
    filter_upwards [hnear] with y hy
    rw [hw']
    change (1-axis n K y^2/(n:ℝ))*deriv f (axis n K y) = c*U*y*f (axis n K y)-b
    rw [(hf _ hy).2]
    change c*(U*y)*f (axis n K y)-b = _
    ring
  refine ⟨hF,exact_channel hw hF ?_,exact_channel hw hF he⟩
  filter_upwards [hnear,he] with y hy he'
  have h : deriv F y = X y*U := ((hf _ hy).1.hasDerivAt.comp y (Axis.axis_deriv y)).deriv
  rw [h,← mul_assoc,he']
  ring

variable {F X : ℝ → ℝ}

private lemma Channel.sub (h : Channel t U a b p q) (hT : T ∈ I)
    (hf : residual t U a b F X T = 0) :
    |weight t U T*(X T-q T) - a*T*(F T-p T)| ≤ ε := by
  have he : weight t U T*(X T-q T) - a*T*(F T-p T) =
      residual t U a b F X T - residual t U a b p q T := by unfold residual; ring
  rw [he,hf,zero_sub,abs_neg]
  exact h.value T hT

private lemma Channel.dsub (h : Channel t U a b p q) (hT : T ∈ I)
    (hf : dResidual t U a F X T = 0) :
    |weight t U T*(deriv X T-deriv q T) - (drift t U T*(X T-q T) +
      a*((F T-p T)+T*(deriv F T-deriv p T)))| ≤ ε := by
  have he : weight t U T*(deriv X T-deriv q T) - (drift t U T*(X T-q T) +
      a*((F T-p T)+T*(deriv F T-deriv p T))) =
      dResidual t U a F X T - dResidual t U a p q T := by unfold dResidual; ring
  rw [he,hf,zero_sub,abs_neg]
  exact h.rate T hT

def jet (F X : ℝ → ℝ) (T : ℝ) : Jet5 :=
  ⟨F T,deriv F T,deriv (deriv F) T,X T,deriv X T⟩

/-- Error in each coefficient before weighting. The last two use the transverse equation. -/
theorem bounds (hs : s.Covers n K) (hf : Equation n c b f) (hc : |c| ≤ 1)
    (h₀ : |f 0-p 0| ≤ 170*ε) (hd : Defects (1/n) (Axis.speed n K) c b p q)
    (hT : T ∈ I) :
    let F := f ∘ axis n K
    let X := deriv f ∘ axis n K
    |F T-p T| ≤ 5600*ε ∧ |deriv F T-deriv p T| ≤ 30000*ε ∧
    |deriv (deriv F) T-deriv (deriv p) T| ≤ 200000*ε ∧
    |X T-q T| ≤ 30000*ε ∧ |deriv X T-deriv q T| ≤ 200000*ε := by
  let U := Axis.speed n K
  let F := f ∘ axis n K
  have ht : 1/(n:ℝ) ∈ Icc (0:ℝ) (1/41) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hs.1⟩
  have hU : U ∈ Icc (0:ℝ) 2.1 :=
    ⟨(Axis.speed_bounds hs).1,(Axis.speed_bounds hs).2.trans (by cases s <;> norm_num [Axis.cut])⟩
  have ha : |c*U^2| ≤ 4.41 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg U)]
    exact (mul_le_mul hc (pow_le_pow_left₀ hU.1 hU.2 2) (sq_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hx : |c*U| ≤ 4.41 := by
    rw [abs_mul,abs_of_nonneg hU.1]
    exact (mul_le_mul hc hU.2 hU.1 (by norm_num)).trans (by norm_num)
  have he : |F T-p T| ≤ 5600*ε := by
    refine barrier (s := weight (1/n) U) (g := fun y => F y-p y)
      (v := fun y => deriv F y-deriv p y) (fun y hy => (geometry ht hU hy).1) (le_of_abs_le ha)
      (fun y hy => (hf.jets hs hy).1.hasDerivAt.sub (hd.regular y hy).hasDerivAt)
      ?_ (fun y hy => hd.diagonal.sub hy (hf.jets hs hy).2.1.2.1) hT
    simpa [F,axis] using h₀
  obtain ⟨hw,hw'⟩ := geometry ht hU hT
  obtain ⟨_,⟨_,h₁,h₂⟩,_,h₃,h₄⟩ := hf.jets hs hT
  have hv := rate_bound hw ha hT he (hd.diagonal.sub hT h₁)
  have hz := rate_bound hw hx hT he (hd.transverse.sub hT h₃)
  have hv' := second_bound hw hw' ha hT he hv hv (hd.diagonal.dsub hT h₂)
  have hz' := second_bound hw hw' hx hT he hv hz (hd.transverse.dsub hT h₄)
  exact ⟨he,hv,hv',hz,hz'⟩

/-- All five anisotropically weighted errors are paid for together. -/
theorem close (hs : s.Covers n K) (hf : Equation n c b f) (hc : |c| ≤ 1)
    (h₀ : |f 0-p 0| ≤ 170*ε) (hd : Defects (1/n) (Axis.speed n K) c b p q)
    (hT : T ∈ I) :
    (jet (f ∘ axis n K) (deriv f ∘ axis n K) T - jet p q T).norm ≤ 1/10^18 := by
  obtain ⟨he,hv,hv',hz,hz'⟩ := bounds hs hf hc h₀ hd hT
  simp only [Jet5.norm,Jet5.val_sub,Jet5.dT_sub,Jet5.dTT_sub,Jet5.dx_sub,Jet5.dTx_sub,jet]
  linarith only [he,hv,hz,hv',hz']

open C14

/-- Round up every division in Horner's rule, using `0 ≤ t ≤ 1/41`. -/
private def major : List ℤ → ℕ
  | [] => 0
  | a::p => a.natAbs + (major p + 40)/41

private lemma major_bound (ht : t ∈ Icc (0:ℝ) (1/41)) (l : List ℤ) :
    |P.row t l| ≤ major l := by
  induction l with
  | nil => simp [P.row,Dense.eval,major]
  | cons a l ih =>
    change |(a:ℝ)+t*P.row t l| ≤ _
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg ht.1,major,Nat.cast_add]
    refine add_le_add (by simp) ((mul_le_mul ht.2 ih (abs_nonneg _) (by norm_num)).trans ?_)
    have h : (major l:ℝ) ≤ 41 * (((major l + 40)/41 : ℕ):ℝ) := by
      exact_mod_cast (show major l ≤ 41*((major l+40)/41) by omega)
    linarith

def midpoint : ℚ := (Substitution.root false + Substitution.root true)/2

def center (l : List ℤ) (t : ℝ) := (midpoint:ℝ)*(1+t*P.row t l/(den:ℝ))

private lemma root_error : |√(π/2)-(midpoint:ℝ)| ≤ 1.5/10^20 := by
  have hl : (Substitution.root false:ℝ) ≤ √(π/2) :=
    Real.le_sqrt_of_sq_le (by norm_num [Substitution.root];linarith only [pi_gt_d20])
  have hu : √(π/2) ≤ (Substitution.root true:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by norm_num [Substitution.root],
      by norm_num [Substitution.root];linarith only [pi_lt_d20]⟩
  norm_num [abs_le,midpoint,Substitution.root] at hl hu ⊢
  constructor <;> linarith

private lemma initial {l : List ℤ} {z : ℝ} (hn : 41 ≤ (n:ℝ))
    (hl : major l ≤ 18014398509481984)
    (he : |z-approx l (1/n)| ≤ 1/10^24) (hp : |p 0-center l (1/n)| ≤ 1/10^21) :
    |z-p 0| ≤ 170*ε := by
  have ht : 1/(n:ℝ) ∈ Icc (0:ℝ) (1/41) :=
    ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hn⟩
  have hm : |P.row (1/n) l| ≤ (den:ℝ) := (major_bound ht l).trans (by
    unfold den
    exact_mod_cast hl)
  have hd : (0:ℝ) < den := by norm_num [den]
  have h : |1+1/(n:ℝ)*P.row (1/n) l/(den:ℝ)| ≤ 1.03 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_mul,abs_of_nonneg ht.1,abs_of_pos hd]
    have h' := div_le_div_of_nonneg_right (mul_le_mul ht.2 hm (abs_nonneg _) (by norm_num)) hd.le
    rw [mul_div_cancel_right₀ _ hd.ne'] at h'
    linarith
  have hb : |approx l (1/n)-center l (1/n)| ≤ 1.5/10^20*1.03 := by
    rw [approx,center,← sub_mul,abs_mul]
    exact mul_le_mul root_error h (abs_nonneg _) (by norm_num)
  rw [abs_sub_comm] at hp
  exact (abs_sub_le z (approx l (1/n)) (p 0)).trans ((add_le_add he
    ((abs_sub_le _ (center l (1/n)) _).trans (add_le_add hb hp))).trans (by norm_num))

theorem mass_initial (hn : 41 ≤ (n:ℝ)) (hp : |p 0-center coeff₀ (1/n)| ≤ 1/10^21) :
    |angularM n 0-p 0| ≤ 170*ε := by
  rw [← Diagonal.base]
  exact initial hn (by decide +kernel) (error₀ hn) hp

theorem retained_initial (hn : 41 ≤ (n:ℝ)) (hp : |p 0-center coeff₁ (1/n)| ≤ 1/10^21) :
    |angularN n 0-p 0| ≤ 170*ε := by
  rw [← Diagonal.retained]
  exact initial hn (by decide +kernel) (error₁ hn) hp

private lemma abs_c (hn : 41 ≤ (n:ℝ)) : |1-1/(n:ℝ)| ≤ 1 := by
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 41) hn
  rw [abs_of_nonneg (by linarith : 0 ≤ 1-1/(n:ℝ))]
  exact sub_le_self _ (by positivity)

theorem mass (hs : s.Covers n K) (hp : |p 0-center coeff₀ (1/n)| ≤ 1/10^21)
    (hd : Defects (1/n) (Axis.speed n K) (1-1/(n:ℝ)) 1 p q) (hT : T ∈ I) :
    (jet (angularM n ∘ axis n K) (deriv (angularM n) ∘ axis n K) T - jet p q T).norm ≤
      1/10^18 :=
  close hs (mass_equation (by linarith [hs.1])) (abs_c hs.1) (mass_initial hs.1 hp) hd hT

theorem retained (hs : s.Covers n K) (hp : |p 0-center coeff₁ (1/n)| ≤ 1/10^21)
    (hd : Defects (1/n) (Axis.speed n K) 1 1 p q) (hT : T ∈ I) :
    (jet (angularN n ∘ axis n K) (deriv (angularN n) ∘ axis n K) T - jet p q T).norm ≤
      1/10^18 :=
  close hs (retained_equation (by linarith [hs.1])) (by norm_num) (retained_initial hs.1 hp) hd hT

theorem G (hs : s.Covers n K) (hp : |p 0-1| ≤ 1/10^21)
    (hd : Defects (1/n) (Axis.speed n K) (1-1/(n:ℝ)) 0 p q) (hT : T ∈ I) :
    (jet (angularG₀ n ∘ axis n K) (deriv (angularG₀ n) ∘ axis n K) T - jet p q T).norm ≤
      1/10^18 := by
  refine close hs (G_equation (by linarith [hs.1])) (abs_c hs.1) ?_ hd hT
  rw [abs_sub_comm]
  simpa [angularG₀] using hp.trans (by norm_num : (1:ℝ)/10^21 ≤ 170*ε)

end SphericalCovering.AngularLoss.Exterior.C16.Seed
