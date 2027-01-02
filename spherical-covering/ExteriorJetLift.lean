module

public import ExteriorJet
public import ExteriorMixed

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16
open Real Finset SignedTangent Diagonal Set Filter Topology

/-! A five-entry jet on the diagonal `x = U*T`. Take the independent x
partial first; the T derivative of that partial is the mixed entry. -/

def lift (U z : ℝ) (f : ℝ → ℝ → ℝ) : Jet5 :=
  let F := fun y => f y (U*y)
  let X := fun y => deriv (f y) (U*y)
  ⟨F z,deriv F z,deriv (deriv F) z,X z,deriv X z⟩

structure HasJet (U z : ℝ) (f : ℝ → ℝ → ℝ) (p : Jet5) : Prop where
  val : f z (U*z) = p.val
  near : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (fun t => f t (U*t)) y
  dT : HasDerivAt (fun t => f t (U*t)) p.dT z
  dTT : HasDerivAt (deriv (fun t => f t (U*t))) p.dTT z
  xnear : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (f y) (U*y)
  dx : HasDerivAt (f z) p.dx (U*z)
  dTx : HasDerivAt (fun t => deriv (f t) (U*t)) p.dTx z

namespace HasJet
variable {U z : ℝ} {p q : Jet5} {f g : ℝ → ℝ → ℝ} {n : ℕ}

theorem eq (h : HasJet U z f p) : lift U z f = p :=
  Jet5.ext h.val h.dT.deriv h.dTT.deriv h.dx.deriv h.dTx.deriv

theorem identify (h : HasJet U z f p) : HasJet U z f (lift U z f) := by rw [h.eq];exact h

theorem transfer (hf : HasJet U z f p) (hg : HasJet U z g q) (hx : U*z ∈ band n)
    (he : ∀ t x, x ∈ band n → f t x = g t x) : p = q := by
  have hnear : ∀ᶠ t in 𝓝 z, U*t ∈ band n :=
    (continuous_const.mul continuous_id).continuousAt.eventually (isOpen_Ioo.mem_nhds hx)
  have hd : (fun t => f t (U*t)) =ᶠ[𝓝 z] (fun t => g t (U*t)) :=
    hnear.mono fun t ht => he t _ ht
  have hdd : deriv (fun t => f t (U*t)) =ᶠ[𝓝 z] deriv (fun t => g t (U*t)) :=
    (eventually_eventually_nhds.mpr hd).mono fun _ hy => EventuallyEq.deriv_eq hy
  have hm : (fun t => deriv (f t) (U*t)) =ᶠ[𝓝 z] (fun t => deriv (g t) (U*t)) := by
    filter_upwards [hnear] with t ht
    exact (show f t =ᶠ[𝓝 (U*t)] g t from
      Eventually.mono (isOpen_Ioo.mem_nhds ht) fun x hx => he t x hx).deriv_eq
  rw [← hf.eq,← hg.eq]
  exact Jet5.ext hd.eq_of_nhds hd.deriv_eq hdd.deriv_eq hm.eq_of_nhds hm.deriv_eq

theorem const (a : ℝ) : HasJet U z (fun _ _ => a) (Jet5.C a) := by
  constructor
  · rfl
  · exact Eventually.of_forall fun _ => differentiableAt_const _
  · exact hasDerivAt_const _ _
  · simp only [deriv_const'];exact hasDerivAt_const _ _
  · exact Eventually.of_forall fun _ => differentiableAt_const _
  · exact hasDerivAt_const _ _
  · simp only [deriv_const]; exact hasDerivAt_const _ _

theorem param : HasJet U z (fun t _ => t) (Jet5.T z) := by
  constructor
  · rfl
  · exact Eventually.of_forall fun _ => differentiableAt_id
  · exact hasDerivAt_id' _
  · simp only [deriv_id''];exact hasDerivAt_const _ _
  · exact Eventually.of_forall fun _ => differentiableAt_const _
  · exact hasDerivAt_const _ _
  · simp only [deriv_const];exact hasDerivAt_const _ _

theorem arg : HasJet U z (fun _ x => x) (Jet5.X U z) := by
  have hd (y : ℝ) : HasDerivAt (fun t => U*t) U y :=
    ((hasDerivAt_id' y).const_mul U).congr_deriv (mul_one _)
  constructor
  · rfl
  · exact Eventually.of_forall fun y => (hd y).differentiableAt
  · exact hd z
  · rw [funext (fun y => (hd y).deriv)];exact hasDerivAt_const _ _
  · exact Eventually.of_forall fun _ => differentiableAt_id
  · exact hasDerivAt_id' _
  · simp only [deriv_id''];exact hasDerivAt_const _ _

theorem add (hf : HasJet U z f p) (hg : HasJet U z g q) :
    HasJet U z (fun t x => f t x+g t x) (p+q) := by
  refine ⟨congrArg₂ (·+·) hf.val hg.val,?_,hf.dT.add hg.dT,?_,?_,hf.dx.add hg.dx,?_⟩
  · exact (hf.near.and hg.near).mono fun _ h => h.1.add h.2
  · refine (hf.dTT.add hg.dTT).congr_of_eventuallyEq ?_
    exact (hf.near.and hg.near).mono fun _ h => (h.1.hasDerivAt.add h.2.hasDerivAt).deriv
  · exact (hf.xnear.and hg.xnear).mono fun _ h => h.1.add h.2
  · refine (hf.dTx.add hg.dTx).congr_of_eventuallyEq ?_
    exact (hf.xnear.and hg.xnear).mono fun _ h => (h.1.hasDerivAt.add h.2.hasDerivAt).deriv

theorem sub (hf : HasJet U z f p) (hg : HasJet U z g q) :
    HasJet U z (fun t x => f t x-g t x) (p-q) := by
  refine ⟨congrArg₂ (·-·) hf.val hg.val,?_,hf.dT.sub hg.dT,?_,?_,hf.dx.sub hg.dx,?_⟩
  · exact (hf.near.and hg.near).mono fun _ h => h.1.sub h.2
  · refine (hf.dTT.sub hg.dTT).congr_of_eventuallyEq ?_
    exact (hf.near.and hg.near).mono fun _ h => (h.1.hasDerivAt.sub h.2.hasDerivAt).deriv
  · exact (hf.xnear.and hg.xnear).mono fun _ h => h.1.sub h.2
  · refine (hf.dTx.sub hg.dTx).congr_of_eventuallyEq ?_
    exact (hf.xnear.and hg.xnear).mono fun _ h => (h.1.hasDerivAt.sub h.2.hasDerivAt).deriv

theorem mul (hf : HasJet U z f p) (hg : HasJet U z g q) :
    HasJet U z (fun t x => f t x*g t x) (p*q) := by
  refine ⟨congrArg₂ (·*·) hf.val hg.val,?_,(hf.dT.mul hg.dT).congr_deriv ?_,?_,?_,
    (hf.dx.mul hg.dx).congr_deriv ?_,?_⟩
  · exact (hf.near.and hg.near).mono fun _ h => h.1.mul h.2
  · rw [hf.val,hg.val];rfl
  · refine (((hf.dTT.mul hg.dT).add (hf.dT.mul hg.dTT)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact (hf.near.and hg.near).mono fun _ h => (h.1.hasDerivAt.mul h.2.hasDerivAt).deriv
    rw [hf.dT.deriv,hg.dT.deriv,hf.val,hg.val]
    change _ = p.dTT*q.val+2*p.dT*q.dT+p.val*q.dTT
    ring
  · exact (hf.xnear.and hg.xnear).mono fun _ h => h.1.mul h.2
  · rw [hf.val,hg.val];rfl
  · refine (((hf.dTx.mul hg.dT).add (hf.dT.mul hg.dTx)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact (hf.xnear.and hg.xnear).mono fun _ h => (h.1.hasDerivAt.mul h.2.hasDerivAt).deriv
    rw [hf.dx.deriv,hg.dx.deriv,hf.val,hg.val]
    change _ = p.dTx*q.val+p.dx*q.dT+p.dT*q.dx+p.val*q.dTx
    ring

theorem pow (hf : HasJet U z f p) (m : ℕ) : HasJet U z (fun t x => f t x ^ m) (p^m) := by
  induction m with
  | zero => simp only [pow_zero]; exact const 1
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem sum {k : ℕ} {a : ℕ → ℝ → ℝ → ℝ} {b : ℕ → Jet5}
    (h : ∀ i ∈ range k, HasJet U z (a i) (b i)) :
    HasJet U z (fun t x => ∑ i ∈ range k, a i t x) (∑ i ∈ range k, b i) := by
  induction k with
  | zero => simp only [range_zero,sum_empty]; exact const 0
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ]
    exact (ih fun i hi => h i (mem_range.mpr (by have := mem_range.mp hi;omega))).add
      (h k (mem_range.mpr (Nat.lt_succ_self k)))

/-- A one-variable input with a known derivative on a neighbourhood. -/
theorem scalar {a b : ℝ → ℝ} (h : ∀ᶠ y in 𝓝 (U*z), HasDerivAt a (b y) y)
    (hb : DifferentiableAt ℝ b (U*z)) : HasJet U z (fun _ => a) (lift U z (fun _ => a)) := by
  have d (y : ℝ) : HasDerivAt (fun t => U*t) U y :=
    ((hasDerivAt_id' y).const_mul U).congr_deriv (mul_one _)
  have hy : ∀ᶠ y in 𝓝 z, HasDerivAt a (b (U*y)) (U*y) := (d z).continuousAt.eventually h
  have hc := hb.hasDerivAt.comp z (d z)
  refine ⟨rfl,hy.mono fun y he => (he.comp y (d y)).differentiableAt,
    (h.self_of_nhds.comp z (d z)).differentiableAt.hasDerivAt,?_,
    hy.mono fun _ he => he.differentiableAt,h.self_of_nhds.differentiableAt.hasDerivAt,?_⟩
  · exact ((hc.mul_const U).congr_of_eventuallyEq (show deriv (fun t => a (U*t)) =ᶠ[𝓝 z] _
      from hy.mono fun y he => (he.comp y (d y)).deriv)).differentiableAt.hasDerivAt
  exact (hc.congr_of_eventuallyEq (show (fun t => deriv a (U*t)) =ᶠ[𝓝 z] _ from
    hy.mono fun _ he => he.deriv)).differentiableAt.hasDerivAt

theorem moment_at (hn : 3 < (n:ℝ)) (hx : U*z ∈ band n) {m j : ℕ} (hj : j ≤ m) :
    HasJet U z (fun _ x => moment n x m j) (lift U z (fun _ x => moment n x m j)) := by
  apply scalar (b := fun x => -(1+(m:ℝ)/n)*moment n x (m+2) (j+1))
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with x h
    exact moment_deriv hn h hj
  exact ((moment_deriv hn hx (by omega : j+1 ≤ m+2)).const_mul _).differentiableAt

theorem mixed_at (hn : 3 < (n:ℝ)) (hx : U*z ∈ band n) (K : ℝ) (i a b : ℕ) :
    HasJet U z (fun t x => mixed n K t x i a b) (lift U z (fun t x => mixed n K t x i a b)) := by
  have h (j : ℕ) (hj : j ∈ range (i+1)) :=
    (((const (U := U) (z := z) (i.choose j:ℝ)).mul (param.pow (i-j))).mul
      (const ((√K/n)^j))).mul (moment_at hn hx (by have := mem_range.mp hj;omega : j+b ≤ i+a+b))
  exact (sum h).identify

theorem G_at (hn : 3 < (n:ℝ)) (hx : U*z ∈ band n) :
    HasJet U z (fun _ => angularG₀ n) (lift U z (fun _ => angularG₀ n)) := by
  have hp : 0 < (n:ℝ) := by linarith
  have h (y : ℝ) : HasDerivAt (fun t : ℝ => 1-t^2/(n:ℝ)) (-(2*y)/n) y := by
    refine ((((hasDerivAt_id' y).pow 2).div_const (n:ℝ)).const_sub 1).congr_deriv ?_
    norm_num
    ring
  have hv {y : ℝ} (hy : y ∈ band n) : 0 < 1-y^2/(n:ℝ) :=
    sub_pos.mpr ((div_lt_one hp).mpr (sub_pos.mp (rad_pos hp hy)))
  apply scalar (b := Gx n)
  · filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ((h y).rpow_const (p := -((n:ℝ)-1)/2) (.inl (hv hy).ne')).congr_deriv (by
      unfold Gx;ring)
  exact (((h (U*z)).rpow_const (p := -((n:ℝ)-1)/2-1) (.inl (hv hx).ne')).const_mul
    (-((n:ℝ)-1)/2)).differentiableAt.mul (show DifferentiableAt ℝ (fun y : ℝ => -(2*y)/n) (U*z)
    by fun_prop)

end HasJet

open Slope

variable {n k : ℕ} {K z c γ : ℝ} {s : Strip}
local notation "𝒞" => Jet5.C
local notation "𝕋" => Jet5.T
local notation "𝕏" => Jet5.X

def guideJet (s : Strip) (γ z : ℝ) := 1 + 𝒞 γ * (𝕋 z - 𝒞 (row s).ζ)^2

def Gjet (n : ℕ) (K z : ℝ) := lift (Axis.speed n K) z (fun _ => angularG₀ n)

theorem guide_jet (s : Strip) (γ U z : ℝ) :
    HasJet U z (fun t _ => guide s γ t) (guideJet s γ z) :=
  (HasJet.const 1).add ((HasJet.const γ).mul
    ((HasJet.param.sub (HasJet.const (row s).ζ)).pow 2))

theorem jet_domain (hs : s.Covers n K) (ht : z ∈ Icc (0:ℝ) 1) :
    Jet5.Domain (√K) (1/n) (Axis.speed n K) z := by
  have hk := zero_lt_one.trans hs.2.1
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hk' : K ≤ 2.45^2 := by
    have h := hs.2.2.2
    cases s <;> norm_num [Strip.b] at h ⊢ <;> linarith
  obtain ⟨ha,hb⟩ := Axis.speed_bounds hs
  refine ⟨one_le_sqrt.mpr hs.2.1.le,Real.sqrt_le_iff.mpr ⟨by norm_num,hk'⟩,by positivity,
    one_div_le_one_div_of_le (by norm_num) hs.1,ha,hb.trans ?_,?_,ht.1,ht.2⟩
  · cases s <;> norm_num [Axis.cut]
  rw [Axis.speed,div_le_iff₀ (sqrt_pos.mpr hk),← sq,sq_sqrt hk.le,regularA,← mul_div_assoc,
    div_le_iff₀ (by linarith [hs.1] : 0 < (n:ℝ)-1)]
  linarith [hs.1]

private theorem delta_jet (hk : 0 < K) :
    HasJet (Axis.speed n K) z (fun t x => √K*x-n*regularA n K*t) (𝒞 (√K)*Jet5.δ) := by
  have h : 𝒞 (√K)*𝕏 (Axis.speed n K) z - 𝒞 (n*regularA n K)*𝕋 z = 𝒞 (√K)*Jet5.δ := by
    have he : √K * Axis.speed n K = n*regularA n K := by
      rw [Axis.speed,mul_div_cancel₀ _ (sqrt_pos.mpr hk).ne']
    ext <;> simp [Jet5.C,Jet5.X,Jet5.T,Jet5.δ,← mul_assoc,he]
  rw [← h]
  exact ((HasJet.const (√K)).mul HasJet.arg).sub ((HasJet.const _).mul HasJet.param)

def Pjet (n : ℕ) (K z : ℝ) (m : ℕ) :=
  lift (Axis.speed n K) z (fun t x => P n K t x m)

def Qjet (n : ℕ) (K z : ℝ) (m : ℕ) :=
  lift (Axis.speed n K) z (fun t x => Q n K t x m)

def Yjet (n : ℕ) (K z : ℝ) (m : ℕ) :=
  lift (Axis.speed n K) z (fun t x => Y n K t x m)

theorem Pjet_zero (n : ℕ) (K z : ℝ) :
    Pjet n K z 0 = lift (Axis.speed n K) z (fun _ => angularM n) := by
  simp only [Pjet,P_zero]

theorem Qjet_one (n : ℕ) (K z : ℝ) :
    Qjet n K z 1 = lift (Axis.speed n K) z (fun _ => angularN n) := by
  simp only [Qjet,Q_one]

section Recurrence
variable (hn : 3 < (n:ℝ)) (hx : axis n K z ∈ band n)
include hn hx

theorem P_hasJet (m : ℕ) :
    HasJet (Axis.speed n K) z (fun t x => P n K t x m) (Pjet n K z m) :=
  HasJet.mixed_at hn hx K m 0 0

theorem Q_hasJet (m : ℕ) :
    HasJet (Axis.speed n K) z (fun t x => Q n K t x m) (Qjet n K z m) :=
  HasJet.mixed_at hn hx K (m-1) 1 0

theorem Y_hasJet (m : ℕ) :
    HasJet (Axis.speed n K) z (fun t x => Y n K t x m) (Yjet n K z m) :=
  HasJet.mixed_at hn hx K (m-1) 0 1

theorem Pjet_succ (m : ℕ) :
    Pjet n K z (m+1) = 𝕋 z * Qjet n K z (m+1) +
      𝒞 (√K*(1/n)) * Yjet n K z (m+1) := by
  rw [mul_one_div]
  exact (P_hasJet hn hx (m+1)).transfer ((HasJet.param.mul (Q_hasJet hn hx (m+1))).add
    ((HasJet.const (√K/n)).mul (Y_hasJet hn hx (m+1)))) hx (fun _ _ h => P_succ hn h m)

theorem Yjet_row (k : ℕ) :
    Jet5.yRow (√K) (1/n) (Axis.speed n K) z (Pjet n K z) (Qjet n K z) (Yjet n K z) k =
      𝕋 z ^ k := by
  cases k with
  | zero =>
    have he := ((HasJet.const (1-1/(n:ℝ))).mul
      ((Y_hasJet hn hx 1).add (HasJet.arg.mul (Q_hasJet hn hx 1)))).transfer
      (HasJet.const 1) hx (fun _ _ h => Y_one hn h)
    simpa [Jet5.yRow,sub_eq_add_neg] using he
  | succ m =>
    have he := ((HasJet.const (1+(m:ℝ)*(1/n))).mul
      ((Y_hasJet hn hx (m+2)).add (HasJet.arg.mul (Q_hasJet hn hx (m+2))))).transfer
      ((HasJet.param.pow (m+1)).add
        ((HasJet.const (((m:ℝ)+1)*(√K/n))).mul (P_hasJet hn hx m))) hx
      (fun _ _ h => Y_step hn h m)
    simp only [Jet5.yRow,Nat.cast_succ,add_sub_cancel_right,mul_one_div,Nat.add_sub_cancel] at he ⊢
    exact sub_eq_of_eq_add he

theorem Qjet_row (k : ℕ) :
    Jet5.qRow (√K) (1/n) (Axis.speed n K) z (Pjet n K z) (Qjet n K z) k =
      (𝒞 (√K*(1/n)) - 𝒞 (1/n)*𝕏 (Axis.speed n K) z*𝕋 z)*𝕋 z^k := by
  have hT := HasJet.param (U := Axis.speed n K) (z := z)
  have hX := HasJet.arg (U := Axis.speed n K) (z := z)
  have hS := (HasJet.const 1).sub ((HasJet.const (1/(n:ℝ))).mul (hX.pow 2))
  have hA := hT.sub ((HasJet.const (√K/n)).mul hX)
  have hV := ((HasJet.const (1/(n:ℝ))).mul (hA.pow 2)).add (hS.mul (HasJet.const ((√K/n)^2)))
  have hB := ((HasJet.const (√K/n)).sub (((HasJet.const (1/(n:ℝ))).mul hX).mul hT)).mul
    (hT.pow k)
  have he := ((hS.mul (HasJet.const (1+(k:ℝ)*(1/n)))).mul (Q_hasJet hn hx (k+2))).transfer
    ((((hA.mul (HasJet.const (1-1/(n:ℝ)))).mul (P_hasJet hn hx k)).add
      (((HasJet.const (k:ℝ)).mul hV).mul (Q_hasJet hn hx k))).add hB)
    hx (fun _ _ h => Q_step hn h k)
  simp only [Jet5.qRow,Jet5.aJet,Jet5.s,mul_one_div,Jet5.C_one] at he ⊢
  linear_combination he

end Recurrence

def fjJet (s : Strip) (n : ℕ) (K c γ : ℝ) (k : ℕ) (H D : ℕ → ℝ) (z : ℝ) :=
  Jet5.FJ (√K) (1/n) z (c*(2*angularM n 0)) (guideJet s γ z) (Gjet n K z) k H D
    (Pjet n K z) (Qjet n K z) (Yjet n K z)

def bJet (n : ℕ) (K : ℝ) (k : ℕ) (D B : ℕ → ℝ) (z : ℝ) :=
  Jet5.Bstar (√K) k D B (Pjet n K z) (Yjet n K z)

theorem fj_hasJet (hn : 3 < (n:ℝ)) (hk : 0 < K) (hx : axis n K z ∈ band n)
    (H D : ℕ → ℝ) : HasJet (Axis.speed n K) z
      (fun t => numerator n K (c*(2*angularM n 0)) t (guide s γ t) k H D)
      (fjJet s n K c γ k H D z) := by
  have hw (i : ℕ) : HasJet (Axis.speed n K) z (fun t x => W n K t x (i+1))
      (Jet5.wJet (√K) (1/n) z (Qjet n K z (i+1)) (Yjet n K z (i+1))) :=
    (HasJet.param.mul (Q_hasJet hn hx (i+1))).sub
      ((HasJet.const ((1-1/(n:ℝ))*√K)).mul (Y_hasJet hn hx (i+1)))
  have hcorr : HasJet (Axis.speed n K) z (fun t x => correction n K t x k H)
      (∑ i ∈ range (k+1), 𝒞 (H i)*Jet5.wJet (√K) (1/n) z (Qjet n K z (i+1)) (Yjet n K z (i+1))) := by
    have he : (fun t x => correction n K t x k H) = fun t x =>
        ∑ i ∈ range (k+1), H i*W n K t x (i+1) := by
      funext t x
      rw [correction,expansion,expansion,mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [W,Q,Y,Nat.add_sub_cancel]
      ring
    rw [he]
    exact HasJet.sum fun i _ => (HasJet.const (H i)).mul (hw i)
  have hC : HasJet (Axis.speed n K) z (fun t x => expansion n K t x k D 1 0)
      (∑ i ∈ range (k+1), 𝒞 (D i)*Qjet n K z (i+1)) :=
    HasJet.sum fun i _ => (HasJet.const (D i)).mul (Q_hasJet hn hx (i+1))
  have hM : HasJet (Axis.speed n K) z (fun _ => angularM n) (Pjet n K z 0) := by
    simpa only [P_zero] using P_hasJet hn hx 0
  exact ((((HasJet.const (c*(2*angularM n 0))).mul (HasJet.G_at hn hx)).sub hcorr).sub
    ((delta_jet hk).mul hC)).sub (hM.mul (guide_jet s γ _ _))

theorem b_hasJet (hn : 3 < (n:ℝ)) (hx : axis n K z ∈ band n) (D B : ℕ → ℝ) :
    HasJet (Axis.speed n K) z (fun t x => third n K t x k D B) (bJet n K k D B z) := by
  have hy : HasJet (Axis.speed n K) z (fun t x => expansion n K t x k D 0 1)
      (∑ i ∈ range (k+1), 𝒞 (D i)*Yjet n K z (i+1)) :=
    HasJet.sum fun i _ => (HasJet.const (D i)).mul (Y_hasJet hn hx (i+1))
  have hp : HasJet (Axis.speed n K) z (fun t x => expansion n K t x k B 0 0)
      (∑ i ∈ range (k+1), 𝒞 (B i)*Pjet n K z i) :=
    HasJet.sum fun i _ => (HasJet.const (B i)).mul (P_hasJet hn hx i)
  exact ((HasJet.const (√K)).mul hy).sub hp

/-- On an open neighbourhood, the x partial of the first numerator agrees
with the second numerator, so even at 0 and 1 its derivative is the mixed jet. -/
theorem second_jet (hn : 3 < (n:ℝ)) (hk : 0 < K) (hx : axis n K z ∈ band n)
    (H D : ℕ → ℝ) :
    secondAt s n K c γ k H D z = (fjJet s n K c γ k H D z).dx ∧
    HasDerivAt (secondAt s n K c γ k H D) (fjJet s n K c γ k H D z).dTx z := by
  have hj := fj_hasJet (s := s) (c := c) (γ := γ) (k := k) hn hk hx H D
  have he : secondAt s n K c γ k H D =ᶠ[𝓝 z]
      fun t => deriv (numerator n K (c*(2*angularM n 0)) t (guide s γ t) k H D) (axis n K t) := by
    filter_upwards [(Axis.axis_deriv (n := n) (K := K) z).continuousAt.eventually
      (isOpen_Ioo.mem_nhds hx)] with t ht
    exact (second_exact hn hk ht H D _ _).deriv.symm
  exact ⟨he.eq_of_nhds.trans hj.dx.deriv,hj.dTx.congr_of_eventuallyEq he⟩

local notation "I₀" => Set.Icc (0:ℝ) 1

/-- Discharge the seven diagonal scalar bounds from the two signed jets.
No partial derivative is recovered by dividing by the axis speed. -/
theorem jetBounds (hs : s.Covers n K) {H D B : ℕ → ℝ}
    (h₁ : ∀ z ∈ I₀, |(fjJet s n K c γ k H D z).val| ≤ (row s).n₁*pico ∧
      |(fjJet s n K c γ k H D z).dT| ≤ (row s).d₁*pico ∧
      |(fjJet s n K c γ k H D z).dTT| ≤ (row s).dd₁*pico)
    (h₂ : ∀ z ∈ I₀, |(fjJet s n K c γ k H D z).dx| ≤ (row s).n₂*pico ∧
      |(fjJet s n K c γ k H D z).dTx| ≤ (row s).d₂*pico)
    (h₃ : ∀ z ∈ I₀, |(bJet n K k D B z).val| ≤ (row s).n₃*pico ∧
      |(bJet n K k D B z).dT| ≤ (row s).d₃*pico) :
    Two (first s n K c γ k H D) ((row s).n₁*pico) ((row s).d₁*pico) ((row s).dd₁*pico) ∧
    One (secondAt s n K c γ k H D) ((row s).n₂*pico) ((row s).d₂*pico) ∧
    One (thirdAt n K k D B) ((row s).n₃*pico) ((row s).d₃*pico) := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have hF (z) (hz : z ∈ I₀) := fj_hasJet (s := s) (c := c) (γ := γ) (k := k) hn hk
    (axis_band hs hz).2 H D
  have hJ (z) (hz : z ∈ I₀) := second_jet (s := s) (c := c) (γ := γ) (k := k) hn hk
    (axis_band hs hz).2 H D
  have hB (z) (hz : z ∈ I₀) := b_hasJet (k := k) hn (axis_band hs hz).2 D B
  refine ⟨?_,?_,?_⟩
  · refine ⟨⟨?_,fun z hz => (hF z hz).dT.differentiableAt,?_⟩,fun z hz => (hF z hz).near,
      fun z hz => (hF z hz).dTT.differentiableAt,?_⟩
    · intro z hz
      exact (congrArg abs (hF z hz).val).trans_le (h₁ z hz).1
    · intro z hz
      exact (congrArg abs (hF z hz).dT.deriv).trans_le (h₁ z hz).2.1
    · intro z hz
      exact (congrArg abs (hF z hz).dTT.deriv).trans_le (h₁ z hz).2.2
  · exact ⟨fun z hz => (congrArg abs (hJ z hz).1).trans_le (h₂ z hz).1,
      fun z hz => (hJ z hz).2.differentiableAt,
      fun z hz => (congrArg abs (hJ z hz).2.deriv).trans_le (h₂ z hz).2⟩
  exact ⟨fun z hz => (congrArg abs (hB z hz).val).trans_le (h₃ z hz).1,
    fun z hz => (hB z hz).dT.differentiableAt,
    fun z hz => (congrArg abs (hB z hz).dT.deriv).trans_le (h₃ z hz).2⟩

end SphericalCovering.AngularLoss.Exterior.C16
