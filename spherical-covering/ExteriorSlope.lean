module

public import ExteriorTransport
public import ExteriorKernel

@[expose] public section

/-! From Aquila's one-variable numerator bounds (C16) to the two exact
zeros and derivative tests in (C3). The scalar comparisons are on the
unclipped interval; the final fields have continuous extensions to ℝ. -/

noncomputable section
namespace SphericalCovering.AngularLoss.Exterior
open Real Set Filter Topology MeasureTheory ConeTransfer
open scoped Classical

variable {s : Strip} {n : ℕ} {K t c z : ℝ}
local notation "I" => Icc (0:ℝ) 1

theorem displacement (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hu : tangentRoot n K t ≤ 1) :
    reference n K t ∈ I ∧ |reference n K t-tangentRoot n K t| ≤ s.err/n := by
  obtain ⟨hz,hd⟩ := reference_bounds hs ht ht₀ he hu
  exact ⟨hz,hd.trans (div_le_div_of_nonneg_right
    (by cases s <;> norm_num [Strip.err]) (Nat.cast_nonneg n))⟩

namespace Slope

/-- Row of the scalar reference and residual checks. `n₁` through `d₃`
are the seven entries of (C16), in units of 10⁻¹². -/
structure Row where
  ζ : ℝ
  left : ℝ
  right : ℝ
  r : ℝ
  b : ℝ
  m : ℝ
  md : ℝ
  mdd : ℝ
  D : ℝ
  Dd : ℝ
  ld : ℝ
  n₁ : ℝ
  d₁ : ℝ
  dd₁ : ℝ
  n₂ : ℝ
  d₂ : ℝ
  n₃ : ℝ
  d₃ : ℝ
  e : ℝ
  ed : ℝ
  edd : ℝ
  g : ℝ
  δH : ℝ
  δC : ℝ

def row : Strip → Row
  | .first => ⟨0.83,0.76,0.91,1,0.74,0.65,0.7,1.6,1.5,3,1.5,
      30,800,70000,200,40000,60,15000,0.05,2,120,1,400,1000⟩
  | .second => ⟨0.89,0.83,0.96,1.41,1.56,0.49,0.80,3.5,0.38,1.14,3,
      300,4000,80000,2000,35000,2000,35000,0.62,10.5,250,5,200,82⟩
  | .third => ⟨0.89,0.916,0.945,2,2.11,0.38,1.38,2.4,0.37,0.46,3,
      10,200,30000,30,4000,20,600,0.03,0.8,100,0.1,90,40⟩

def nano : ℝ := 1/1000000000
def pico : ℝ := 1/1000000000000

/-- All differentiability checks below concern a single real variable. -/
structure One (f : ℝ → ℝ) (A B : ℝ) : Prop where
  val : ∀ x ∈ I, |f x| ≤ A
  diff : ∀ x ∈ I, DifferentiableAt ℝ f x
  slope : ∀ x ∈ I, |deriv f x| ≤ B

structure Two (f : ℝ → ℝ) (A B C : ℝ) : Prop extends One f A B where
  near : ∀ x ∈ I, ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ f u
  diff₂ : ∀ x ∈ I, DifferentiableAt ℝ (deriv f) x
  slope₂ : ∀ x ∈ I, |deriv (deriv f) x| ≤ C

structure Lower (f : ℝ → ℝ) (m B : ℝ) : Prop where
  pos : 0 < m
  val : ∀ x ∈ I, m ≤ f x
  diff : ∀ x ∈ I, DifferentiableAt ℝ f x
  slope : ∀ x ∈ I, |deriv f x| ≤ B

private lemma bound {u v k m A : ℝ} (hm : 0 < m) (hv : m ≤ v)
    (h : |v*u| ≤ k) (hk : k ≤ m*A) : |u| ≤ A := by
  apply le_of_mul_le_mul_left _ hm
  rw [abs_mul,abs_of_pos (hm.trans_le hv)] at h
  exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans (h.trans hk)

private lemma recover {f g a : ℝ → ℝ} {x : ℝ} (hh : ∀ᶠ u in 𝓝 x, g u * a u = f u)
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f x) (hp : 0 < g x) :
    DifferentiableAt ℝ a x ∧ g x*deriv a x = deriv f x - deriv g x*a x := by
  have he : a =ᶠ[𝓝 x] fun u => f u / g u := by
    filter_upwards [hg.continuousAt.eventually_ne hp.ne',hh] with u hu he
    rw [← he,mul_div_cancel_left₀ _ hu]
  have ha := (hf.div hg hp.ne').congr_of_eventuallyEq he
  have hh' : (fun u => g u * a u) =ᶠ[𝓝 x] f := hh
  have hd := (hg.hasDerivAt.mul ha.hasDerivAt).congr_of_eventuallyEq hh'.symm
  exact ⟨ha,by linarith only [hd.deriv]⟩

private lemma one {f g a : ℝ → ℝ} {m b A B U V : ℝ} (hh : ∀ x, g x * a x = f x)
    (hg : Lower g m b) (hf : One f A B) (hu : A ≤ m*U) (hv : B+b*U ≤ m*V) :
    One a U V := by
  have ha (x) (hx : x ∈ I) := recover (x := x) (a := a) (Filter.Eventually.of_forall hh)
    (hg.diff x hx) (hf.diff x hx) (hg.pos.trans_le (hg.val x hx))
  have hval (x) (hx : x ∈ I) : |a x| ≤ U :=
    bound hg.pos (hg.val x hx) (by rw [hh];exact hf.val x hx) hu
  refine ⟨hval,fun x hx => (ha x hx).1,fun x hx => bound hg.pos (hg.val x hx) ?_ hv⟩
  rw [(ha x hx).2]
  refine (abs_sub _ _).trans (add_le_add (hf.slope x hx) ?_)
  rw [abs_mul]
  exact mul_le_mul (hg.slope x hx) (hval x hx) (abs_nonneg _) ((abs_nonneg _).trans (hg.slope x hx))

private lemma two {f g a : ℝ → ℝ} {m b d A B C U V W : ℝ}
    (hh : ∀ x, g x * a x = f x) (hg : Lower g m b) (hf : Two f A B C)
    (hgn : ∀ x ∈ I, ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ g u)
    (hg' : ∀ x ∈ I, DifferentiableAt ℝ (deriv g) x ∧ |deriv (deriv g) x| ≤ d)
    (hu : A ≤ m*U) (hv : B+b*U ≤ m*V) (hw : C+2*b*V+d*U ≤ m*W) : Two a U V W := by
  have ha := one hh hg hf.toOne hu hv
  have hn (x) (hx : x ∈ I) : ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ a u ∧
      g u * deriv a u = deriv f u - deriv g u * a u := by
    filter_upwards [(hg.diff x hx).continuousAt.eventually
      (eventually_gt_nhds (hg.pos.trans_le (hg.val x hx))),hgn x hx,hf.near x hx] with u hu hgu hfu
    exact recover (x := u) (a := a) (Filter.Eventually.of_forall hh) hgu hfu hu
  have h₂ (x) (hx : x ∈ I) : DifferentiableAt ℝ (deriv a) x ∧
      g x*deriv (deriv a) x = deriv (deriv f) x - deriv (deriv g) x * a x - 2*deriv g x * deriv a x := by
    have hp := hg.pos.trans_le (hg.val x hx)
    have he := (hn x hx).mono fun _ hu => hu.2
    have hd := (hf.diff₂ x hx).hasDerivAt.sub ((hg' x hx).1.hasDerivAt.mul (ha.diff x hx).hasDerivAt)
    have h := recover (a := deriv a) (f := deriv f - deriv g * a) he
      (hg.diff x hx) hd.differentiableAt hp
    rw [hd.deriv] at h
    exact ⟨h.1,by linarith only [h.2]⟩
  refine ⟨ha,fun x hx => (hn x hx).mono fun _ hu => hu.1,
    fun x hx => (h₂ x hx).1,fun x hx => bound hg.pos (hg.val x hx) ?_ hw⟩
  rw [(h₂ x hx).2]
  have h₁ := mul_le_mul (hg' x hx).2 (ha.val x hx) (abs_nonneg _) ((abs_nonneg _).trans (hg' x hx).2)
  have h₃ := mul_le_mul (hg.slope x hx) (ha.slope x hx) (abs_nonneg _)
    ((abs_nonneg _).trans (hg.slope x hx))
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h₁,h₃,hf.slope₂ x hx]

def M (n : ℕ) (K T : ℝ) := angularM n (axis n K T)
def N (n : ℕ) (K T : ℝ) := angularN n (axis n K T)
def Mx (n : ℕ) (K T : ℝ) := deriv (angularM n) (axis n K T)
def guide (s : Strip) (γ T : ℝ) := 1+γ*(T-(row s).ζ)^2

/-- Check the mass and retention kernels on the regular axis only.
The derivative of `Mx` is in `T`, not in the scaled abscissa. -/
structure MassTest (s : Strip) (n : ℕ) (K : ℝ) : Prop where
  mass : Lower (M n K) (row s).m (1.1*(row s).b)
  massNear : ∀ x ∈ I, ∀ᶠ u in 𝓝 x, DifferentiableAt ℝ (M n K) u
  mass₂ : ∀ x ∈ I, DifferentiableAt ℝ (deriv (M n K)) x ∧
    |deriv (deriv (M n K)) x| ≤ 2*(row s).b^2
  retained : Lower (N n K) (row s).m (1.1*(row s).b)
  partialX : One (Mx n K) 1.1 (2*(row s).b)

/-- The three numerators in (C16), on `x = b*T`. `f,g,j` here are
the unshifted diagonal observables. -/
structure Residuals (s : Strip) (n : ℕ) (K γ : ℝ) (f g j : ℝ → ℝ) : Prop where
  F : Two (fun T => M n K T * (f T-guide s γ T))
    ((row s).n₁*pico) ((row s).d₁*pico) ((row s).dd₁*pico)
  G : One (fun T => √K*N n K T*g T + Mx n K T*(f T-guide s γ T))
    ((row s).n₂*pico) ((row s).d₂*pico)
  J : One (fun T => M n K T*j T) ((row s).n₃*pico) ((row s).d₃*pico)

variable {γ : ℝ} {f g j d m l : ℝ → ℝ}

private lemma residual_F (hm : MassTest s n K) (h : Residuals s n K γ f g j) :
    Two (fun T => f T-guide s γ T) ((row s).e*nano) ((row s).ed*nano) ((row s).edd*nano) := by
  refine two (fun _ => rfl) hm.mass h.F hm.massNear hm.mass₂ ?_ ?_ ?_ <;>
    cases s <;> norm_num [row,nano,pico]

private lemma residual_j (hm : MassTest s n K) (h : Residuals s n K γ f g j) :
    One j (5*nano) (100*nano) := by
  refine one (fun _ => rfl) hm.mass h.J ?_ ?_ <;> cases s <;> norm_num [row,nano,pico]

private lemma subtractProduct {u v w : ℝ → ℝ} {A B C D E F : ℝ}
    (h : One (fun x => u x + v x*w x) A B) (hv : One v C D) (hw : One w E F) :
    One u (A+C*E) (B+D*E+C*F) := by
  have hu (x) (hx : x ∈ I) : DifferentiableAt ℝ u x := by
    have he := (h.diff x hx).sub ((hv.diff x hx).mul (hw.diff x hx))
    exact he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp only [Pi.sub_apply,Pi.mul_apply,add_sub_cancel_right])
  refine ⟨fun x hx => ?_,hu,fun x hx => ?_⟩
  · have he := (abs_sub (u x+v x*w x) (v x*w x)).trans (add_le_add (h.val x hx)
      (show |v x*w x| ≤ C*E by
        rw [abs_mul]
        exact mul_le_mul (hv.val x hx) (hw.val x hx) (abs_nonneg _)
          ((abs_nonneg _).trans (hv.val x hx))))
    rwa [add_sub_cancel_right] at he
  have he : HasDerivAt (fun y => u y+v y*w y)
      (deriv u x + (deriv v x*w x + v x*deriv w x)) x :=
    (hu x hx).hasDerivAt.add ((hv.diff x hx).hasDerivAt.mul (hw.diff x hx).hasDerivAt)
  have h₁ := h.slope x hx
  rw [he.deriv] at h₁
  have h₂ : |deriv v x*w x| ≤ D*E := by
    rw [abs_mul]
    exact mul_le_mul (hv.slope x hx) (hw.val x hx) (abs_nonneg _)
      ((abs_nonneg _).trans (hv.slope x hx))
  have h₃ : |v x*deriv w x| ≤ C*F := by
    rw [abs_mul]
    exact mul_le_mul (hv.val x hx) (hw.slope x hx) (abs_nonneg _)
      ((abs_nonneg _).trans (hv.val x hx))
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,(abs_le.mp h₃).2],
    by linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₃).1]⟩

private lemma residual_g (hs : s.Covers n K) (hm : MassTest s n K)
    (h : Residuals s n K γ f g j) : One g ((row s).g*nano) (150*nano) := by
  have hr : (row s).r ≤ √K ∧ √K ≤ 2.45 := by
    constructor
    · exact Real.le_sqrt_of_sq_le ((show (row s).r^2 ≤ s.b.lo by cases s <;> norm_num [row,Strip.b]).trans
        hs.2.2.1)
    exact sqrt_le_iff.mpr ⟨by norm_num,hs.2.2.2.trans
      (show s.b.hi ≤ (2.45:ℝ)^2 by cases s <;> norm_num [row,Strip.b])⟩
  have hv : Lower (fun T => √K*N n K T) ((row s).r*(row s).m) (2.45*(1.1*(row s).b)) := by
    refine ⟨by cases s <;> norm_num [row],fun x hx =>
      mul_le_mul hr.1 (hm.retained.val x hx) hm.retained.pos.le (sqrt_nonneg _),
      fun x hx => (hm.retained.diff x hx).const_mul _,fun x hx => ?_⟩
    rw [deriv_const_mul _ (hm.retained.diff x hx),abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul hr.2 (hm.retained.slope x hx) (abs_nonneg _) (by norm_num)
  have hG := subtractProduct (u := fun x => √K*N n K x*g x) h.G hm.partialX
    (residual_F hm h).toOne
  refine one (fun _ => rfl) hv hG ?_ ?_ <;> cases s <;> norm_num [row,nano,pico]

/-- Entrywise bounds for the remaining axis moments. `m = E(S-Y)`,
`l = E(Y)`, `d` is the response coefficient `D₁`. -/
structure Response (s : Strip) (m d l : ℝ → ℝ) : Prop where
  mDiff : ∀ T ∈ I, DifferentiableAt ℝ m T
  mSlope : ∀ T ∈ I, (row s).md ≤ deriv m T
  mDiff₂ : ∀ T ∈ I, DifferentiableAt ℝ (deriv m) T
  mBend : ∀ T ∈ I, |deriv (deriv m) T| ≤ (row s).mdd
  dBound : One d (row s).D (row s).Dd
  lBound : One l 3 (row s).ld

def δH (f m : ℝ → ℝ) (z : ℝ) := deriv f z / deriv m z
def δC (f g m d : ℝ → ℝ) (z : ℝ) := g z - δH f m z*d z

private lemma guide_deriv (s : Strip) (γ x : ℝ) :
    HasDerivAt (guide s γ) (2*γ*(x-(row s).ζ)) x := by
  unfold guide
  convert ((((hasDerivAt_id' x).sub_const (row s).ζ).pow 2).const_mul γ).const_add 1 using 1
  norm_num
  ring

private lemma derivative_F (hm : MassTest s n K) (h : Residuals s n K γ f g j)
    (x : ℝ) (hx : x ∈ I) :
    HasDerivAt f (deriv f x) x ∧ |deriv f x - 2*γ*(x-(row s).ζ)| ≤ (row s).ed*nano ∧
    HasDerivAt (deriv f) (deriv (deriv f) x) x ∧ |deriv (deriv f) x - 2*γ| ≤ (row s).edd*nano := by
  let E := fun x => f x - guide s γ x
  have he := residual_F hm h
  have hEq : f = E + guide s γ := by funext u; simp [E]
  have hi : ∀ᶠ u in 𝓝 x, HasDerivAt f (deriv E u + 2*γ*(u-(row s).ζ)) u := by
    filter_upwards [he.near x hx] with u hu
    exact hEq.symm ▸ (hu.hasDerivAt.add (guide_deriv s γ u))
  have h₁ := hi.self_of_nhds
  have h₂ : HasDerivAt (deriv f) (deriv (deriv E) x + 2*γ*1) x := by
    have hd := (he.diff₂ x hx).hasDerivAt.add (((hasDerivAt_id' x).sub_const (row s).ζ).const_mul (2*γ))
    exact hd.congr_of_eventuallyEq (hi.mono fun _ hu => hu.deriv)
  refine ⟨h₁.differentiableAt.hasDerivAt,?_,h₂.differentiableAt.hasDerivAt,?_⟩
  · rw [h₁.deriv,add_sub_cancel_right]; exact he.slope x hx
  rw [h₂.deriv,mul_one,add_sub_cancel_right]; exact he.slope₂ x hx

structure Reference (s : Strip) (γ z : ℝ) : Prop where
  left : (row s).left ≤ z
  right : z ≤ (row s).right
  lower : 999*nano ≤ γ
  upper : γ ≤ 1001*nano

lemma Reference.mem (hr : Reference s γ z) : z ∈ Ioo (0:ℝ) 1 := by
  have hn : 0 < (row s).left ∧ (row s).right < 1 := by cases s <;> norm_num [row]
  exact ⟨hn.1.trans_le hr.left,hr.right.trans_lt hn.2⟩

theorem corrections (hs : s.Covers n K) (hm : MassTest s n K) (hr : Reference s γ z)
    (h : Residuals s n K γ f g j) (hw : Response s m d l) :
    |δH f m z| ≤ (row s).δH*nano ∧ |δC f g m d z| ≤ (row s).δC*nano := by
  have hz := Ioo_subset_Icc_self hr.mem
  have ht : 0 < (row s).md ∧ 0 ≤ (row s).δH*nano ∧
      (row s).ed*nano + 2*(1001*nano)*max ((row s).ζ-(row s).left) ((row s).right-(row s).ζ) ≤ (row s).md*((row s).δH*nano) ∧
      (row s).g*nano + (row s).δH*nano*(row s).D ≤ (row s).δC*nano := by cases s <;> norm_num [row,nano]
  have hh : |δH f m z| ≤ (row s).δH*nano := by
    have hp := ht.1.trans_le (hw.mSlope z hz)
    unfold δH
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm _ (deriv m z)]
    refine le_trans ?_ (ht.2.2.1.trans (mul_le_mul_of_nonneg_right (hw.mSlope z hz) ht.2.1))
    have hh : |z-(row s).ζ| ≤ max ((row s).ζ-(row s).left) ((row s).right-(row s).ζ) :=
      abs_le.mpr ⟨by linarith [le_max_left ((row s).ζ-(row s).left) ((row s).right-(row s).ζ),hr.left],
        (sub_le_sub_right hr.right _).trans (le_max_right _ _)⟩
    have hg : 0 ≤ γ := (by norm_num [nano] : 0 ≤ 999*nano).trans hr.lower
    have h₁ : |2*γ*(z-(row s).ζ)| ≤ 2*(1001*nano)*max ((row s).ζ-(row s).left) ((row s).right-(row s).ζ) := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*γ)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr.upper (by norm_num)) hh (abs_nonneg _)
        (by norm_num [nano])
    have h₂ := (derivative_F hm h z hz).2.1
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1],
      by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩
  refine ⟨hh,(abs_sub _ _).trans ((add_le_add ((residual_g hs hm h).val z hz) ?_).trans ht.2.2.2)⟩
  rw [abs_mul]
  exact mul_le_mul hh (hw.dBound.val z hz) (abs_nonneg _) ht.2.1

private lemma smooth (hs : s.Covers n K) (hm : MassTest s n K) (hr : Reference s γ z)
    (h : Residuals s n K γ f g j) (hw : Response s m d l) (φ : Fields)
    (hf : ∀ T ∈ I, φ.F T = f T - δH f m z*m T)
    (hg : ∀ T ∈ I, φ.g T = g T - δH f m z*d T - δC f g m d z)
    (hj : ∀ T ∈ I, φ.j T = j T + δC f g m d z*l T) :
    φ.Smooth z ∧ ∀ x ∈ I, |φ.j x| ≤ 0.005 := by
  let H := δH f m z
  let C := δC f g m d z
  have hz := Ioo_subset_Icc_self hr.mem
  obtain ⟨hH,hC⟩ := corrections hs hm hr h hw
  have h₁ := residual_g hs hm h
  have h₂ := residual_j hm h
  have num : 0 < (row s).md ∧ 0 ≤ (row s).δH*nano ∧ 0 ≤ (row s).δC*nano ∧
      (row s).edd*nano + (row s).δH*nano*(row s).mdd ≤ 998*nano ∧
      150*nano + (row s).δH*nano*(row s).Dd ≤ 0.000002 ∧
      100*nano + (row s).δC*nano*(row s).ld ≤ 0.000002 ∧
      5*nano + (row s).δC*nano*3 ≤ 0.005 := by
    cases s <;> norm_num [row,nano]
  obtain ⟨hmd,hhn,hcn,hbend,hg',hj',hb⟩ := num
  constructor
  · let clip := Kernel.clip
    let a := fun x => deriv f (clip x) - H * deriv m (clip x)
    have hclip : Continuous clip := Kernel.clip_continuous
    have hm' (x) : clip x ∈ I := Kernel.clip_mem x
    have he (x) (hx : x ∈ I) : a x = deriv f x - H*deriv m x := by
      unfold a clip
      rw [Kernel.clip_eq hx]
    have hc : Continuous a := by
      apply continuous_iff_continuousAt.mpr
      intro x
      have hv := (derivative_F hm h (clip x) (hm' x)).2.2.1.continuousAt
      have hu := (hw.mDiff₂ _ (hm' x)).continuousAt
      exact (hv.comp hclip.continuousAt).sub (continuousAt_const.mul (hu.comp hclip.continuousAt))
    apply φ.smooth_of_derivatives hz _ (a := a) _ hc
    · intro x hx
      have hx' := Ioo_subset_Icc_self hx
      rw [he x hx']
      have hd := (derivative_F hm h x hx').1.sub ((hw.mDiff x hx').hasDerivAt.const_mul H)
      exact hd.congr_of_eventuallyEq ((show ∀ᶠ u in 𝓝 x, u ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hx.1 hx.2).mono
        fun u hu => hf u (Ioo_subset_Icc_self hu))
    · intro x hx
      have hx' := Ioo_subset_Icc_self hx
      obtain ⟨_,_,hd,hh⟩ := derivative_F hm h x hx'
      have ht := hd.sub ((hw.mDiff₂ x hx').hasDerivAt.const_mul H)
      have hv : |H*deriv (deriv m) x| ≤ (row s).δH*nano*(row s).mdd := by
        rw [abs_mul]
        exact mul_le_mul hH (hw.mBend x hx') (abs_nonneg _) hhn
      refine ⟨_,ht.congr_of_eventuallyEq ((show ∀ᶠ u in 𝓝 x, u ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hx.1 hx.2).mono
        fun u hu => he u (Ioo_subset_Icc_self hu)),?_⟩
      have h₃ : 0.000003 = 3000*nano := by norm_num [nano]
      rw [h₃]
      constructor <;> linarith only [hr.lower,hr.upper,hbend,(abs_le.mp hh).1,(abs_le.mp hh).2,
        (abs_le.mp hv).1,(abs_le.mp hv).2]
    · intro x hx
      have hx' := Ioo_subset_Icc_self hx
      have ht := ((h₁.diff x hx').hasDerivAt.sub ((hw.dBound.diff x hx').hasDerivAt.const_mul H)).sub_const C
      refine ⟨_,ht.congr_of_eventuallyEq ((show ∀ᶠ u in 𝓝 x, u ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hx.1 hx.2).mono
        fun u hu => hg u (Ioo_subset_Icc_self hu)),?_⟩
      refine (abs_sub _ _).trans ((add_le_add (h₁.slope x hx') ?_).trans hg')
      rw [abs_mul]
      exact mul_le_mul hH (hw.dBound.slope x hx') (abs_nonneg _) hhn
    · intro x hx
      have hx' := Ioo_subset_Icc_self hx
      have ht := (h₂.diff x hx').hasDerivAt.add ((hw.lBound.diff x hx').hasDerivAt.const_mul C)
      refine ⟨_,ht.congr_of_eventuallyEq ((show ∀ᶠ u in 𝓝 x, u ∈ Ioo (0:ℝ) 1 from Ioo_mem_nhds hx.1 hx.2).mono
        fun u hu => hj u (Ioo_subset_Icc_self hu)),?_⟩
      refine (abs_add_le _ _).trans ((add_le_add (h₂.slope x hx') ?_).trans hj')
      rw [abs_mul]
      exact mul_le_mul hC (hw.lBound.slope x hx') (abs_nonneg _) hcn
    · rw [hg z hz,δC,sub_self]
    rw [he z hz]
    unfold H δH
    rw [div_mul_cancel₀ _ (hmd.trans_le (hw.mSlope z hz)).ne',sub_self]
  intro x hx
  rw [hj x hx]
  refine (abs_add_le _ _).trans ((add_le_add (h₂.val x hx) ?_).trans hb)
  rw [abs_mul]
  exact mul_le_mul hC (hw.lBound.val x hx) (abs_nonneg _) hcn

def column (n : ℕ) (K T : ℝ) := tangentRoot n K (axis n K T)

def excess (n : ℕ) (K T : ℝ) :=
  T * N n K T / M n K T - (1-1/(n:ℝ))*column n K T

/-- The axis response coefficient `D₁=m₁,u/z`. Here the derivatives are
taken before restriction to the diagonal (in the scaled abscissa). -/
def response (n : ℕ) (K T : ℝ) :=
  let Z := fun x => angularN n x / angularM n x
  let x := axis n K T
  (T*deriv Z x - (1-1/(n:ℝ))*deriv (tangentRoot n K) x) / (√K * Z x)

private lemma ray_add (hs : s.Covers n K) {T : ℝ} (hT : T ∈ I)
    {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) (p : ℝ) :
    let x := axis n K T
    let A := fun y => (rayY n K x y,rayS n K T x y)
    rayAverage n x (fun y => u (A y) + p * v (A y)) =
      rayAverage n x (fun y => u (A y)) + p * rayAverage n x (fun y => v (A y)) := by
  intro x A
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  obtain ⟨hx,hb⟩ := axis_band hs hT
  have hi {a : ℝ × ℝ → ℝ} (ha : Continuous a) :
      IntegrableOn (fun y => a (A y) * angularKernel n x y) (Ioi (0:ℝ)) := by
    let w := fun q : ℝ × ℝ => a (√K*q.2,T*q.1+√K*q.2/n)
    simpa only [A,x,w,rayY,rayS,mul_assoc] using
      integrable_ray hn hx hb (show Continuous w by unfold w;fun_prop)
  unfold rayAverage
  simp only [add_mul,mul_assoc p,integral_add (hi hu) ((hi hv).const_mul p),
    integral_const_mul,add_div,mul_div_assoc]

private lemma column_eq (hs : s.Covers n K) {T : ℝ} (hT : T ∈ I) :
    rayAverage n (axis n K T) (rayY n K (axis n K T)) = column n K T := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hx := (axis_band hs hT).2
  have hp : 0 < (n:ℝ) := by linarith
  have hw : angularTailWeight n (axis n K T) ≠ 0 :=
    left_ne_zero_of_mul (show angularTailWeight n (axis n K T) * angularM n (axis n K T) ≠ 0 by
      rw [angular_tail_mass hn hx]
      exact (SignedTangent.q_pos hp (by linarith) hx).ne')
  have h := angular_tail_affine hn hx K 1 0 0
  simp only [one_mul,zero_mul,add_zero,← angular_tail_mass hn hx] at h
  rw [rayAverage,div_eq_iff (mass_pos_ray hn hx).ne',mul_comm,
    ← mul_right_inj' hw,← mul_assoc]
  exact h

private lemma excess_eq (hs : s.Covers n K) {T : ℝ} (hT : T ∈ I) :
    rayAverage n (axis n K T) (fun y => rayS n K T (axis n K T) y-rayY n K (axis n K T) y) =
      excess n K T := by
  let x := axis n K T
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  obtain ⟨hx,hb⟩ := axis_band hs hT
  have hz : IntegrableOn (fun y => angularZ n x y * angularKernel n x y) (Ioi (0:ℝ)) :=
    integrable_ray hn hx hb continuous_fst
  have hy : IntegrableOn (fun y => rayY n K x y * angularKernel n x y) (Ioi (0:ℝ)) := by
    simpa only [x,rayY,mul_assoc] using integrable_ray hn hx hb
      (f := fun p => √K*p.2) (by fun_prop)
  have he (y) : (rayS n K T x y - rayY n K x y) * angularKernel n x y =
      T*(angularZ n x y*angularKernel n x y) -
        (1-1/(n:ℝ))*(rayY n K x y*angularKernel n x y) := by unfold rayS;ring
  rw [excess,← column_eq hs hT]
  unfold M N angularN rayAverage
  unfold x at *
  simp only [he,integral_sub (hz.const_mul T) (hy.const_mul _),integral_const_mul]
  ring

variable {H C B : ℝ → ℝ}

private lemma shift_H (hs : s.Covers n K) (hH : Continuous H) (δ : ℝ)
    {T : ℝ} (hT : T ∈ I) :
    diagonalCorrection n K T (axis n K T) (fun x => H x + δ) =
      diagonalCorrection n K T (axis n K T) H + δ*excess n K T := by
  have hh := ray_add hs hT (u := fun p => (p.2-p.1)*H p.2)
    (v := fun p => p.2-p.1) (by fun_prop) (by fun_prop) δ
  dsimp only at hh
  rw [excess_eq hs hT] at hh
  unfold diagonalCorrection
  rw [← hh]
  congr 1
  funext y
  ring

private lemma shift_C (hs : s.Covers n K) (hC : Continuous C) (hB : Continuous B) (δ : ℝ)
    {T : ℝ} (hT : T ∈ I) :
    Kernel.j n K (fun x => C x + δ) B T =
      Kernel.j n K C B T + δ*column n K T := by
  have hh := ray_add hs hT (u := fun p => p.1*C p.2 - B p.2)
    (v := fun p => p.1) (by fun_prop) (by fun_prop) δ
  dsimp only at hh
  rw [column_eq hs hT] at hh
  unfold Kernel.j
  rw [← hh]
  congr 1
  funext y
  ring

/-- The correction to `H` does not affect the cost test (C2). -/
theorem cost_invariant (hs : s.Covers n K) (hH : Continuous H) (δ : ℝ)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t) (he : SignedTangent.H n t = K*SignedTangent.L n t)
    (hz : reference n K t ∈ I) :
    diagonalCorrection n K (reference n K t) t (fun x => H x + δ) =
      diagonalCorrection n K (reference n K t) t H := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hk := zero_lt_one.trans hs.2.1
  have hk' := sqrt_pos.mpr hk
  have hk₁ := sub_pos.mpr hs.2.1
  obtain ⟨h,_,_,hl,_⟩ := tangent_center_formulas hn hk ht ht₀ he 1
  have h₁ : √K * angularN n t * reference n K t = 1 := by
    unfold reference regularA
    field_simp
    rw [sq_sqrt hk.le]
    field_simp at h
    linarith only [h]
  have h₂ : √K * (1-1/(n:ℝ)) * angularM n t * tangentRoot n K t = 1 := by
    have ht' : 0 < tangentRoot n K t := mul_pos hk' (SignedTangent.L_pos hn ht)
    rw [hl] at ht' ⊢
    exact mul_div_cancel₀ 1 (one_div_pos.mp ht').ne'
  have hex : excess n K (reference n K t) = 0 := by
    unfold excess N M column
    rw [axis_reference hs,sub_eq_zero,div_eq_iff (mass_pos_ray hn ht).ne']
    apply mul_left_cancel₀ hk'.ne'
    linarith only [h₁,h₂]
  simpa only [axis_reference hs,hex,mul_zero,add_zero] using shift_H hs hH δ hz

/-- Unshifted scalar functions. `d` may be any continuous extension
of `response n K` off `[0,1]`; no value there enters the estimates. -/
structure Profile where
  H : ℝ → ℝ
  C : ℝ → ℝ
  b : ℝ → ℝ
  g : ℝ → ℝ
  d : ℝ → ℝ
  hH : Continuous H
  hC : Continuous C
  hb : Continuous b
  hg : Continuous g
  hd : Continuous d

def Profile.hShift (p : Profile) (n : ℕ) (K c z : ℝ) :=
  δH (Kernel.F n K c p.H) (excess n K) z

def Profile.cShift (p : Profile) (n : ℕ) (K c z : ℝ) :=
  δC (Kernel.F n K c p.H) p.g (excess n K) p.d z

def corrected (hs : s.Covers n K) (p : Profile) (c z : ℝ) :=
  let h := p.hShift n K c z
  let k := p.cShift n K c z
  Kernel.fields hs c (H := fun x => p.H x + h) (C := fun x => p.C x + k)
    (g := fun x => p.g x - h*p.d x - k)
    (p.hH.add continuous_const) (p.hC.add continuous_const) p.hb
    ((p.hg.sub (continuous_const.mul p.hd)).sub continuous_const)

theorem corrected_cost (hs : s.Covers n K) (p : Profile)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t) (he : SignedTangent.H n t = K*SignedTangent.L n t)
    (hr : Reference s γ (reference n K t)) (c : ℝ) :
    diagonalCorrection n K (reference n K t) t (corrected hs p c (reference n K t)).H =
      diagonalCorrection n K (reference n K t) t p.H :=
  cost_invariant hs p.hH _ ht ht₀ he (Ioo_subset_Icc_self hr.mem)

/-- Recenter (C16) exactly at the regular reference, and obtain (C3)
and the uniform center bound required by the cone tests. -/
theorem calibrate (hs : s.Covers n K) (p : Profile) (hm : MassTest s n K)
    (hr : Reference s γ z)
    (h : Residuals s n K γ (Kernel.F n K c p.H) p.g (Kernel.j n K p.C p.b))
    (hw : Response s (excess n K) p.d (column n K)) :
    (corrected hs p c z).RegularF n K c ∧ (corrected hs p c z).Smooth z ∧
      ∀ x ∈ I, |(corrected hs p c z).j x| ≤ 0.005 := by
  unfold corrected
  refine ⟨Kernel.regularF hs c _ _ _ _,smooth hs hm hr h hw _ ?_ (fun _ _ => rfl) ?_⟩
  · intro T hT
    rw [Kernel.fields_F hs c _ _ _ _ hT]
    unfold Kernel.F
    rw [shift_H hs p.hH _ hT,← sub_sub]
    rfl
  intro T hT
  rw [Kernel.fields_j hs c _ _ _ _ hT]
  exact shift_C hs p.hC p.hb _ hT

end Slope
end SphericalCovering.AngularLoss.Exterior
