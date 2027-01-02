module

public import ExteriorCertified

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory Set Filter Topology ConeTransfer SignedTangent Slope Diagonal

variable {s : Strip} {n : ℕ} {K T x t c : ℝ}

private def avg (n : ℕ) (x : ℝ) (f : ℝ × ℝ → ℝ) := bracket n x f / angularM n x

private lemma avg_add (hn : 3 < (n:ℝ)) (hx : x ∈ band n) {f g : ℝ × ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (b : ℝ) :
    avg n x (fun z => f z + b*g z) = avg n x f + b*avg n x g := by
  unfold avg
  have h := bracket_sub hn hx 1 (-b) hf hg
  simp only [one_mul,neg_mul,sub_neg_eq_add] at h
  rw [h,add_div,mul_div_assoc]

private lemma avg_one (hn : 3 < (n:ℝ)) (hx : x ∈ band n) : avg n x (fun _ => 1) = 1 := by
  simp only [avg,bracket,one_mul]
  exact div_self (mass_pos_ray hn hx).ne'

private lemma avg_y (hn : 3 < (n:ℝ)) (hx : x ∈ band n) :
    avg n x (fun z => √K*z.2) = tangentRoot n K x := by
  have hp : 0 < (n:ℝ) := by linarith
  have hw : angularTailWeight n x ≠ 0 :=
    left_ne_zero_of_mul (show angularTailWeight n x * angularM n x ≠ 0 by
      rw [angular_tail_mass hn hx]
      exact (q_pos hp (by linarith) hx).ne')
  have h := angular_tail_affine hn hx K 1 0 0
  simp only [one_mul,zero_mul,add_zero,← angular_tail_mass hn hx] at h
  rw [avg,div_eq_iff (mass_pos_ray hn hx).ne',mul_comm,← mul_right_inj' hw,← mul_assoc]
  simpa only [bracket, tangentRoot, mul_assoc] using h

private lemma cost_formula (hs : s.Covers n K) (hx : x ∈ band n) (p : Profile) (z : ℝ) :
    let h := p.hShift n K c z
    let φ := corrected hs p c z
    φ.cost n K c T x = tangentValue n c x - diagonalCorrection n K T x p.H -
      rayV n K T x * rayAverage n x (fun y => angularZ n x y * p.C (rayS n K T x y)) -
      φ.F T - h * (T * Axis.Z n x - (1-1/(n:ℝ))*tangentRoot n K x) -
      rayV n K T x * Axis.Z n x * (p.g T - h*p.d T) := by
  intro h φ
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  let Y := fun u : ℝ × ℝ => √K*u.2
  let S₀ := fun u : ℝ × ℝ => T*u.1+Y u/n
  let U := fun u => (S₀ u-Y u)*p.H (S₀ u)
  let V := fun u : ℝ × ℝ => u.1*p.C (S₀ u)
  let r := rayV n K T x
  let a := h*T+r*(p.g T-h*p.d T)
  let b := -h*(1-1/(n:ℝ))
  have hu : Continuous U := by have := p.hH; unfold U S₀ Y; fun_prop
  have hv : Continuous V := by have := p.hC; unfold V S₀ Y; fun_prop
  have he : φ.cost n K c T x = tangentValue n c x - avg n x
      (fun u => U u + r*V u + φ.F T*1 + a*u.1 + b*Y u) := by
    unfold Fields.cost avg bracket rayAverage
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [U,V,S₀,Y,a,b,r,rayS,rayY,φ,corrected,h,Kernel.fields]
    ring
  have hy : Continuous Y := by unfold Y; fun_prop
  rw [he, avg_add hn hx (by fun_prop) hy, avg_add hn hx (by fun_prop) continuous_fst,
    avg_add hn hx (by fun_prop) continuous_const,avg_add hn hx hu hv,avg_one hn hx,
    avg_y hn hx]
  have eu : avg n x U = diagonalCorrection n K T x p.H := by
    simp only [avg,bracket,U,S₀,Y,diagonalCorrection,rayAverage,rayS,rayY,mul_assoc]
  have ev : avg n x V = rayAverage n x (fun y => angularZ n x y * p.C (rayS n K T x y)) := by
    simp only [avg,bracket,V,S₀,Y,rayAverage,rayS,rayY,mul_assoc]
  rw [eu,ev,show avg n x Prod.fst = Axis.Z n x from rfl]
  unfold a b r
  ring

private lemma aux_zero (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (p : Profile) (z : ℝ) :
    (corrected hs p c z).aux s n K T (axis n K T) = 0 := by
  let φ := corrected hs p c z
  let w := axis n K T
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hx := (axis_band hs hT).2
  let U := fun u : ℝ × ℝ => √K*u.2 * φ.C (T*u.1+√K*u.2/n) - φ.b (T*u.1+√K*u.2/n)
  have hu : Continuous U := by have := φ.hC; have := φ.hb; unfold U; fun_prop
  have hj : φ.j T = Kernel.j n K φ.C φ.b T := by
    change Kernel.j n K φ.C φ.b (Kernel.clip T) = _
    rw [Kernel.clip_eq hT]
  have e := avg_add hn hx hu (show Continuous (fun _ : ℝ × ℝ => (1:ℝ)) from continuous_const) (-φ.j T)
  rw [avg_one hn hx,mul_one,hj] at e
  have ez : avg n w U = Kernel.j n K φ.C φ.b T := by
    simp only [avg,bracket,U,w,Kernel.j,rayAverage,rayS,rayY,mul_assoc]
  rw [ez,add_neg_cancel] at e
  change φ.aux s n K T w = 0
  have hv : rayV n K T w = 0 := by unfold rayV w axis; ring
  simpa only [Fields.aux,hv,zero_mul,mul_zero,add_zero,hj,avg,bracket,U,rayAverage,
    rayS,rayY,mul_assoc,w,mul_one,sub_eq_add_neg] using e

def actual (hs : s.Covers n K) (t : ℝ) :=
  corrected hs ((profile hs).complete hs) (centerPrice s n K) (reference n K t)

theorem diagonal (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (t : ℝ) :
    let φ := actual hs t
    let P := φ.cost n K (centerPrice s n K) T
    P (axis n K T) = 0 ∧ HasDerivAt P 0 (axis n K T) ∧ φ.aux s n K T (axis n K T) = 0 := by
  intro φ P
  refine ⟨Fields.diagonal φ hs ?_ T hT,?_,aux_zero hs hT _ _⟩
  · intro u hu
    change Kernel.F n K (centerPrice s n K) φ.H (Kernel.clip u) = _
    rw [Kernel.clip_eq hu]; rfl
  let p := (profile hs).complete hs
  let c := centerPrice s n K
  let h := p.hShift n K c (reference n K t)
  let w := axis n K T
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hx : w ∈ band n := (axis_band hs hT).2
  have hk := sqrt_pos.mpr (zero_lt_one.trans hs.2.1)
  have hz : 0 < Axis.Z n w := by
    rw [Axis.Z,Axis.retained_eq hn hx]
    exact div_pos (div_pos (q_pos hp (by linarith) hx) (J_pos hp (by linarith) hx)) (mass_pos_ray hn hx)
  have dz : DifferentiableAt ℝ (Axis.Z n) w := by
    have d := moment_deriv hn hx (m := 1) (j := 0) (by decide)
    simp only [retained] at d
    exact d.differentiableAt.div (M_deriv hn hx).differentiableAt (mass_pos_ray hn hx).ne'
  have dr : DifferentiableAt ℝ (tangentRoot n K) w :=
    ((SignedTangent.L_deriv hn hx).const_mul (√K)).differentiableAt
  have dv : HasDerivAt (rayV n K T) (√K) w := by
    exact (((hasDerivAt_id' w).sub_const w).const_mul (√K)).congr_deriv (mul_one _)
  have df : HasDerivAt (raw n K c T (degree s) (C16.H s n K) (C16.C s n K))
      (√K*Axis.Z n w*p.g T) w := gradient_exact hs hT _ _
  have d := ((df.sub_const (φ.F T)).sub (((dz.hasDerivAt.const_mul T).sub
    (dr.hasDerivAt.const_mul (1-1/(n:ℝ)))).const_mul h)).sub
      ((dv.mul dz.hasDerivAt).mul_const (p.g T-h*p.d T))
  apply (d.congr_deriv _).congr_of_eventuallyEq
  · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    rw [show P y = (corrected hs p c (reference n K t)).cost n K c T y from rfl,
      cost_formula hs hy]
    have hv : rayV n K T y = √K*y-n*regularA n K*T := by unfold rayV; field_simp
    dsimp only [raw,Pi.sub_apply,Pi.mul_apply]
    rw [← hv]
    rfl
  have he : p.d T * (√K*Axis.Z n w) = T*deriv (Axis.Z n) w -
      (1-1/(n:ℝ))*deriv (tangentRoot n K) w := by
    change Axis.extend n K T * _ = _
    rw [Axis.extend_eq hs hT,response]
    exact div_mul_cancel₀ _ (mul_pos hk hz).ne'
  rw [show rayV n K T w = 0 by unfold rayV w axis; ring]
  linarith only [congrArg (fun v => h*v) he]

/-- First divided difference, filled in by the derivative on the diagonal. -/
def diffAt (a : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  if y = a then deriv f a else (f y - f a)/(y-a)

lemma diffAt_mul (a x : ℝ) (f : ℝ → ℝ) :
    (x-a)*diffAt a f x = f x - f a := by
  unfold diffAt
  split
  · subst x; simp
  · exact mul_div_cancel₀ _ (sub_ne_zero.mpr ‹_›)

/-- Unnormalized `[Z C]` for the shifted polynomial. -/
def retainedC (hs : s.Covers n K) (t T x : ℝ) :=
  let p := (profile hs).complete hs
  let d := p.cShift n K (centerPrice s n K) (reference n K t)
  expansion n K T x (degree s) (C16.C s n K) 1 0 + d*angularN n x

def priceLinear (hs : s.Covers n K) (t T x : ℝ) :=
  retainedC hs t T x + (actual hs t).g T * angularN n x

/-- Remove the explicit transverse term before taking divided differences. -/
def priceBase (hs : s.Covers n K) (t T x : ℝ) :=
  angularM n x * (actual hs t).cost n K (centerPrice s n K) T x +
    rayV n K T x * priceLinear hs t T x

def auxBase (hs : s.Covers n K) (t T x : ℝ) :=
  angularM n x * (actual hs t).aux s n K T x -
    s.b.theta * rayV n K T x * retainedC hs t T x

def priceFactor (hs : s.Covers n K) (t T x : ℝ) :=
  let D := diffAt (axis n K T)
  D (D (priceBase hs t T)) x - √K * D (priceLinear hs t T) x

def auxFactor (hs : s.Covers n K) (t T x : ℝ) :=
  diffAt (axis n K T) (auxBase hs t T) x + s.b.theta * √K * retainedC hs t T x

theorem base_deriv (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (t : ℝ) :
    HasDerivAt (priceBase hs t T) (√K * priceLinear hs t T (axis n K T)) (axis n K T) := by
  let a := axis n K T
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hx := (axis_band hs hT).2
  obtain ⟨hp,hd,_⟩ := diagonal hs hT t
  have dn := moment_deriv hn hx (m := 1) (j := 0) (by decide)
  simp only [retained] at dn
  have dv : HasDerivAt (rayV n K T) (√K) a :=
    (((hasDerivAt_id' a).sub_const a).const_mul (√K)).congr_deriv (mul_one _)
  have dl : DifferentiableAt ℝ (priceLinear hs t T) a :=
    ((expansion_deriv (K := K) (T := T) (k := degree s) hn hx 1 0 (C16.C s n K)).differentiableAt.add
      (dn.differentiableAt.const_mul _)).add (dn.differentiableAt.const_mul _)
  apply (((M_deriv hn hx).mul hd).add (dv.mul dl.hasDerivAt)).congr_deriv
  rw [hp,show rayV n K T a = 0 by unfold rayV a axis; ring]
  ring

/-- Exact middle-interval factorizations, valid on both sides and at the axis. -/
theorem divided (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (t x : ℝ) :
    let φ := actual hs t
    let a := axis n K T
    (x-a)^2 * priceFactor hs t T x = angularM n x * φ.cost n K (centerPrice s n K) T x ∧
    (x-a) * auxFactor hs t T x = angularM n x * φ.aux s n K T x := by
  intro φ a
  obtain ⟨hp,_,hj⟩ := diagonal hs hT t
  have hv : rayV n K T a = 0 := by unfold rayV a axis; ring
  have h₀ : priceBase hs t T a = 0 := by
    rw [priceBase,hv,zero_mul,add_zero]
    exact mul_eq_zero_of_right _ hp
  have h₁ : diffAt a (priceBase hs t T) a = √K * priceLinear hs t T a := by
    simp only [diffAt,↓reduceIte]
    exact (base_deriv hs hT t).deriv
  have h₂ : auxBase hs t T a = 0 := by
    rw [auxBase,hv,mul_zero,zero_mul,sub_zero]
    exact mul_eq_zero_of_right _ hj
  constructor
  · change (x-a)^2 * (diffAt a (diffAt a (priceBase hs t T)) x -
      √K * diffAt a (priceLinear hs t T) x) = _
    rw [mul_sub,sq,mul_assoc,diffAt_mul,h₁,mul_sub,diffAt_mul,h₀,
      mul_assoc (x-a) (x-a),mul_left_comm (x-a) (√K) (diffAt a (priceLinear hs t T) x),
      diffAt_mul,priceBase]
    change _ = angularM n x * (actual hs t).cost n K (centerPrice s n K) T x
    rw [show rayV n K T x = √K*(x-a) from rfl]
    ring
  · change (x-a) * (diffAt a (auxBase hs t T) x + _) = _
    rw [mul_add,diffAt_mul,h₂,auxBase,show rayV n K T x = √K*(x-a) from rfl]
    change _ = angularM n x * (actual hs t).aux s n K T x
    ring

end SphericalCovering.AngularLoss.Exterior.C16.Cone
