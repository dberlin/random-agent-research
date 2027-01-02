module

public import AngularBandsScale
public import AngularBandsDiagonal
public import ExteriorC16Propagation

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularBands.Polynomial
open Real Set Filter Topology Finset Exterior Exterior.C14 Exterior.Slope Exterior.Diagonal
open Exterior.C16 (Jet Jet1 Gseries)
local notation "I₀" => Set.Icc (0:ℝ) 1

variable {n k i a b m j : ℕ} {K : ℝ} {R : Band}

def delta (n m j : ℕ) (x : ℝ) := moment n x m j - series n m j 1122 x

def delta' (n m j : ℕ) (x : ℝ) := -factor n m *
  (moment n x (m+2) (j+1) - series n (m+2) (j+1) 1121 x)

private lemma uniformX (hs : R.Covers n K) (hm : m ≤ 57) (hj : j ≤ m) :
    Jet1 (fun t => delta' n m j (axis n K t)) (270/10^130) 1 := by
  let f := fun t => delta n m j (axis n K t)
  let v := Axis.speed n K
  have hv : 1 ≤ v := by
    have hk := hs.bounds.2.1
    have hp : 0 < K := by linarith
    have he := hs.bounds.2.2.2.2.2.2
    have hd := hs.bounds.2.2.2.2.1
    unfold v Axis.speed
    rw [le_div_iff₀ (sqrt_pos.mpr hp),one_mul]
    have hx : √K ≤ K-1 := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
    linarith
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have h : Two f (270/10^130) (270/10^130) (270/10^130) := uniform hs hm hj
  have hd (t) (ht : t ∈ I₀) : (fun y => delta' n m j (axis n K y)) =ᶠ[𝓝 t]
      fun y => deriv f y / v := by
    have ht' := (Axis.axis_deriv t).continuousAt.eventually (isOpen_Ioo.mem_nhds (axis_bounds hs ht).2.2.2)
    filter_upwards [ht'] with y hy
    have hp : HasDerivAt (delta n m j) (delta' n m j (axis n K y)) (axis n K y) := by
      refine ((moment_deriv (by linarith [hs.bounds.1]) hy hj).sub (series_deriv n m j 1121 _)).congr_deriv ?_
      rw [delta',mul_sub];rfl
    have hy' : HasDerivAt f (delta' n m j (axis n K y)*v) y := hp.comp y (Axis.axis_deriv y)
    rw [hy'.deriv,mul_div_cancel_right₀ _ hv'.ne']
  refine ⟨by norm_num,zero_le_one,⟨?_,?_,?_⟩⟩
  · intro t ht
    rw [(hd t ht).eq_of_nhds,abs_div,abs_of_pos hv']
    exact (div_le_self (abs_nonneg _) hv).trans (h.slope t ht)
  · intro t ht
    exact ((h.diff₂ t ht).div_const v).congr_of_eventuallyEq (hd t ht)
  intro t ht
  rw [(hd t ht).deriv_eq,deriv_div_const,abs_div,abs_of_pos hv',mul_one]
  exact (div_le_self (abs_nonneg _) hv).trans (h.slope₂ t ht)

/-- A monomial in S, with additional powers of Z and yZ. -/
def mixedPoly (n : ℕ) (K T x : ℝ) (i a b : ℕ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (T^(i-j)*series n (i+a+b) (j+b) 1122 x)

def mixedPolyX (n : ℕ) (K T x : ℝ) (i a b : ℕ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (T^(i-j)*deriv (series n (i+a+b) (j+b) 1122) x)

def expandPoly (n : ℕ) (K T x : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) :=
  ∑ i ∈ range (k+1), h i*mixedPoly n K T x i a b

def expandPolyX (n : ℕ) (K T x : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) :=
  ∑ i ∈ range (k+1), h i*mixedPolyX n K T x i a b

/-- Truncated raw residual numerators. The second is a partial x
derivative, not the derivative of N1 along the diagonal. -/
def N1 (n : ℕ) (K L : ℝ) (k : ℕ) (H : ℕ → ℝ) (T : ℝ) :=
  let x := axis n K T
  L*Gseries n 1122 x - (T*expandPoly n K T x k H 1 0 -
    (1-1/(n:ℝ))*√K*expandPoly n K T x k H 0 1) - series n 0 0 1122 x

def N2 (n : ℕ) (K L : ℝ) (k : ℕ) (H C : ℕ → ℝ) (T : ℝ) :=
  let x := axis n K T
  L*deriv (Gseries n 1122) x - (T*expandPolyX n K T x k H 1 0 -
    (1-1/(n:ℝ))*√K*expandPolyX n K T x k H 0 1) -
    √K*expandPoly n K T x k C 1 0 - deriv (series n 0 0 1122) x

def N3 (n : ℕ) (K : ℝ) (k : ℕ) (C B : ℕ → ℝ) (T : ℝ) :=
  let x := axis n K T
  √K*expandPoly n K T x k C 0 1 - expandPoly n K T x k B 0 0

/-- Signed truncation residuals in a single monomial of (C16). -/
def mixedError (n : ℕ) (K : ℝ) (i a b : ℕ) (t : ℝ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (t^(i-j)*delta n (i+a+b) (j+b) (axis n K t))

def expansionError (n : ℕ) (K : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) (t : ℝ) :=
  ∑ i ∈ range (k+1), h i*mixedError n K i a b t

lemma mixed_bound (hs : R.Covers n K) (hi : i ≤ 56) (hm : i+a+b ≤ 57) :
    Jet (mixedError n K i a b) (2/10^124) 57 := by
  have hp : 0 < (n:ℝ) := by linarith [hs.bounds.1]
  let w (j : ℕ) := (i.choose j:ℝ)*(√K/n)^j
  have h (j : ℕ) (hj : j ∈ range (i+1)) :
      Jet (fun t => w j*(t^(i-j)*delta n (i+a+b) (j+b) (axis n K t))) (w j*(270/10^130)) 57 := by
    have hh := uniform hs hm (by have := mem_range.mp hj;omega : j+b ≤ i+a+b)
    have hjet : Jet (fun t => delta n (i+a+b) (j+b) (axis n K t)) (270/10^130) 1 :=
      ⟨by norm_num,zero_le_one,by simpa only [one_pow,mul_one]⟩
    have hfreq : ((i-j:ℕ):ℝ)+1 ≤ 57 := by exact_mod_cast (show i-j+1 ≤ 57 by omega)
    simpa only [abs_of_nonneg (by unfold w;positivity : 0 ≤ w j),one_mul] using
      ((((Jet.power (i-j)).mul hjet).mono le_rfl hfreq).scale (w j))
  refine (Jet.sum (by norm_num : (0:ℝ) ≤ 57) h).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  have hs' : ∑ j ∈ range (i+1), w j = (√K/n+1)^i := by
    rw [add_pow]
    simp only [w,one_pow,one_mul,mul_comm]
  rw [hs']
  have hR := (speed_bounds hs).2.2.1
  have hu : √K/n+1 ≤ (1.12:ℝ) := by field_simp;linarith [hs.bounds.1]
  have hh := (pow_le_pow_left₀ (by positivity) hu i).trans (pow_le_pow_right₀ (by norm_num) hi)
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 270/10^130)).trans (by norm_num)

lemma expansion_bound (hs : R.Covers n K) (hk : k ≤ 56) (hm : k+a+b ≤ 57)
    {h : ℕ → ℝ} (hh : ∑ i ∈ range (k+1), |h i| ≤ 10^40) :
    Jet (expansionError n K k h a b) (2/10^84) 57 := by
  have hv (i) (hi : i ∈ range (k+1)) := (mixed_bound hs
    (by have := mem_range.mp hi;omega : i ≤ 56) (by have := mem_range.mp hi;omega : i+a+b ≤ 57)).scale (h i)
  refine (Jet.sum (by norm_num : (0:ℝ) ≤ 57) hv).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2/10^124)).trans (by norm_num)

def mixedErrorX (n : ℕ) (K : ℝ) (i a b : ℕ) (t : ℝ) :=
  ∑ j ∈ range (i+1), ((i.choose j:ℝ)*(√K/n)^j)*
    (t^(i-j)*delta' n (i+a+b) (j+b) (axis n K t))

def expansionErrorX (n : ℕ) (K : ℝ) (k : ℕ) (h : ℕ → ℝ) (a b : ℕ) (t : ℝ) :=
  ∑ i ∈ range (k+1), h i*mixedErrorX n K i a b t

lemma mixed_boundX (hs : R.Covers n K) (hi : i ≤ 56) (hm : i+a+b ≤ 57) :
    Jet1 (mixedErrorX n K i a b) (2/10^124) 57 := by
  have hp : 0 < (n:ℝ) := by linarith [hs.bounds.1]
  let w (j : ℕ) := (i.choose j:ℝ)*(√K/n)^j
  have h (j : ℕ) (hj : j ∈ range (i+1)) :
      Jet1 (fun t => w j*(t^(i-j)*delta' n (i+a+b) (j+b) (axis n K t))) (w j*(270/10^130)) 57 := by
    have hh := uniformX hs hm (by have := mem_range.mp hj;omega : j+b ≤ i+a+b)
    have hjet : Jet1 (fun t => delta' n (i+a+b) (j+b) (axis n K t)) (270/10^130) 1 :=
      hh
    have hfreq : ((i-j:ℕ):ℝ)+1 ≤ 57 := by exact_mod_cast (show i-j+1 ≤ 57 by omega)
    simpa only [abs_of_nonneg (by unfold w;positivity : 0 ≤ w j),one_mul] using
      ((((Jet.power (i-j)).first.mul hjet).mono le_rfl hfreq).scale (w j))
  refine (Jet1.sum (by norm_num : (0:ℝ) ≤ 57) h).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  have hs' : ∑ j ∈ range (i+1), w j = (√K/n+1)^i := by
    rw [add_pow]
    simp only [w,one_pow,one_mul,mul_comm]
  rw [hs']
  have hR := (speed_bounds hs).2.2.1
  have hu : √K/n+1 ≤ (1.12:ℝ) := by field_simp;linarith [hs.bounds.1]
  have hh := (pow_le_pow_left₀ (by positivity) hu i).trans (pow_le_pow_right₀ (by norm_num) hi)
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 270/10^130)).trans (by norm_num)

lemma expansion_boundX (hs : R.Covers n K) (hk : k ≤ 56) (hm : k+a+b ≤ 57)
    {h : ℕ → ℝ} (hh : ∑ i ∈ range (k+1), |h i| ≤ 10^40) :
    Jet1 (expansionErrorX n K k h a b) (2/10^84) 57 := by
  have hv (i) (hi : i ∈ range (k+1)) := (mixed_boundX hs
    (by have := mem_range.mp hi;omega : i ≤ 56) (by have := mem_range.mp hi;omega : i+a+b ≤ 57)).scale (h i)
  refine (Jet1.sum (by norm_num : (0:ℝ) ≤ 57) hv).mono ?_ le_rfl
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2/10^124)).trans (by norm_num)

lemma expansion_split (h : ℕ → ℝ) (t : ℝ) :
    expansion n K t (axis n K t) k h a b - expandPoly n K t (axis n K t) k h a b =
      expansionError n K k h a b t := by
  unfold expansion expandPoly expansionError
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,mixed,mixedPoly,← Finset.sum_sub_distrib,mixedError]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  unfold delta
  ring

lemma expansionX_split (h : ℕ → ℝ) (t : ℝ) :
    expansionX n K t (axis n K t) k h a b - expandPolyX n K t (axis n K t) k h a b =
      expansionErrorX n K k h a b t := by
  unfold expansionX expandPolyX expansionErrorX
  rw [← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub,mixedX,mixedPolyX,← Finset.sum_sub_distrib,mixedErrorX]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [(series_deriv n (i+a+b) (j+b) 1121 (axis n K t)).deriv]
  unfold delta' factor
  ring

private lemma size (hs : R.Covers n K) :
    |√K| ≤ 6 ∧ |(1-1/(n:ℝ))*√K| ≤ 6 := by
  have hn : 0 < (n:ℝ) := by linarith [hs.bounds.1]
  have hk : √K ≤ 6 := by linarith [(speed_bounds hs).2.2.1]
  rw [abs_of_nonneg (sqrt_nonneg _),abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr (by linarith [hs.bounds.1])))]
  exact ⟨hk,(mul_le_of_le_one_left (sqrt_nonneg _) (sub_le_self _ (by positivity))).trans hk⟩

variable {p : Data}

structure Small (p : Data) : Prop where
  degree : p.degree ≤ 56
  scale : |p.L| ≤ 10^40
  H : ∑ i ∈ range (p.degree+1), |p.H i| ≤ 10^40
  C : ∑ i ∈ range (p.degree+1), |p.C i| ≤ 10^40
  B : ∑ i ∈ range (p.degree+1), |p.B i| ≤ 10^40

theorem first_error (hs : R.Covers n K) (hp : Small p) :
    Jet (fun t => p.u n K t - N1 n K p.L p.degree p.H t) (1/10^80) 58 := by
  have h₁ : Jet (fun t => angularG₀ n (axis n K t)-Gseries n 1122 (axis n K t))
      (1/10^138) 1 := ⟨by norm_num,zero_le_one,by simpa using (Scale.scale_axis hs).1⟩
  have hk := hp.degree
  have h₂ := Jet.variableJet.mul (expansion_bound hs hk (by omega : p.degree+1+0 ≤ 57) hp.H)
  have h₃ := (expansion_bound hs hk (by omega : p.degree+0+1 ≤ 57) hp.H).scale ((1-1/(n:ℝ))*√K)
  have h₄ : Jet (fun t => delta n 0 0 (axis n K t)) (270/10^130) 1 :=
    ⟨by norm_num,zero_le_one,by simpa [delta] using uniform hs (by decide : 0 ≤ 57) le_rfl⟩
  have z := (((h₁.scale p.L).mono le_rfl (by norm_num : (1:ℝ) ≤ 58)).sub
    ((h₂.mono le_rfl (by norm_num : (1:ℝ)+57 ≤ 58)).sub
      (h₃.mono le_rfl (by norm_num : (57:ℝ) ≤ 58)))).sub
    (h₄.mono le_rfl (by norm_num : (1:ℝ) ≤ 58))
  convert z.mono (by linarith only [hp.scale,(size hs).2] : _ ≤ (1:ℝ)/10^80) le_rfl using 1
  ext t
  have hr := sqrt_pos.mpr (by linarith [hs.bounds.2.1] : 0 < K)
  have he : √K*axis n K t = n*regularA n K*t := by
    unfold axis
    rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']
  simp only [Data.u,Data.U,numerator,N1,he,sub_self,zero_mul,sub_zero,
    correction,← expansion_split,delta,base]
  ring

theorem second_error (hs : R.Covers n K) (hp : Small p) :
    Jet1 (fun t => p.ux n K t - N2 n K p.L p.degree p.H p.C t) (1/10^80) 58 := by
  have h₁ : Jet1 (fun t => Gx n (axis n K t)-deriv (Gseries n 1122) (axis n K t))
      (1/10^138) 1 := ⟨by norm_num,zero_le_one,by simpa using (Scale.scale_axis hs).2⟩
  have hk := hp.degree
  have h₂ := Jet.variableJet.first.mul (expansion_boundX hs hk (by omega : p.degree+1+0 ≤ 57) hp.H)
  have h₃ := (expansion_boundX hs hk (by omega : p.degree+0+1 ≤ 57) hp.H).scale ((1-1/(n:ℝ))*√K)
  have h₄ := uniformX hs (by decide : 0 ≤ 57) le_rfl
  have h₅ := (expansion_bound hs hk (by omega : p.degree+1+0 ≤ 57) hp.C).first.scale (√K)
  have z := ((((h₁.scale p.L).mono le_rfl (by norm_num : (1:ℝ) ≤ 58)).sub
    ((h₂.mono le_rfl (by norm_num : (1:ℝ)+57 ≤ 58)).sub
      (h₃.mono le_rfl (by norm_num : (57:ℝ) ≤ 58)))).sub
    (h₅.mono le_rfl (by norm_num : (57:ℝ) ≤ 58))).sub
    (h₄.mono le_rfl (by norm_num : (1:ℝ) ≤ 58))
  convert z.mono (by linarith only [hp.scale,(size hs).1,(size hs).2] :
    _ ≤ (1:ℝ)/10^80) le_rfl using 1
  ext t
  simp only [Data.ux,second,N2,← expansion_split,← expansionX_split,
    delta',(series_deriv n 0 0 1121 (axis n K t)).deriv,factor,Nat.cast_zero,zero_div,add_zero]
  ring

theorem third_error (hs : R.Covers n K) (hp : Small p) :
    Jet (fun t => p.v n K t - N3 n K p.degree p.C p.B t) (1/10^80) 58 := by
  have hk := hp.degree
  have h := ((expansion_bound hs hk (by omega : p.degree+0+1 ≤ 57) hp.C).scale (√K)).sub
    (expansion_bound hs hk (by omega : p.degree+0+0 ≤ 57) hp.B)
  convert h.mono (by linarith only [(size hs).1] : _ ≤ (1:ℝ)/10^80)
    (by norm_num : (57:ℝ) ≤ 58) using 1
  ext t
  simp only [Data.v,Data.V,rayV,axis,sub_self,mul_zero,zero_mul,add_zero,third,N3,← expansion_split]
  ring

private lemma recover_one {f g : ℝ → ℝ} {a b : ℝ}
    (h : One g (0.999*a) (0.999*b)) (e : Jet1 (fun t => f t-g t) (1/10^80) 58)
    (ha : 1/10^18 ≤ a) (hb : 1/10^15 ≤ b) : One f a b := by
  have he : f = (fun t => f t-g t)+g := by ext t;simp
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have h₀ := (abs_add_le _ _).trans (add_le_add (e.one.val t ht) (h.val t ht))
    rw [sub_add_cancel] at h₀
    linarith only [h₀,ha]
  · intro t ht
    exact he.symm ▸ ((e.one.diff t ht).add (h.diff t ht))
  intro t ht
  have hd := ((e.one.diff t ht).hasDerivAt.add (h.diff t ht).hasDerivAt).deriv
  rw [← he] at hd
  rw [hd]
  exact (abs_add_le _ _).trans ((add_le_add (e.one.slope t ht) (h.slope t ht)).trans
    (by linarith only [hb]))

private lemma recover_two {f g : ℝ → ℝ} {a b c : ℝ}
    (h : Two g (0.999*a) (0.999*b) (0.999*c)) (e : Jet (fun t => f t-g t) (1/10^80) 58)
    (ha : 1/10^18 ≤ a) (hb : 1/10^15 ≤ b) (hc : 1/10^12 ≤ c) : Two f a b c := by
  have he : f = (fun t => f t-g t)+g := by ext t;simp
  have hd (t : ℝ) (ht : t ∈ I₀) := by
    have hu : deriv f =ᶠ[𝓝 t] deriv (fun t => f t-g t)+deriv g := by
      filter_upwards [e.two.near t ht,h.near t ht] with u hv hw
      have hh := (hv.hasDerivAt.add hw.hasDerivAt).deriv
      rw [← he] at hh
      exact hh
    exact ((e.two.diff₂ t ht).hasDerivAt.add (h.diff₂ t ht).hasDerivAt).congr_of_eventuallyEq hu
  refine ⟨recover_one h.toOne e.first ha hb,?_,fun t ht => (hd t ht).differentiableAt,?_⟩
  · intro t ht
    filter_upwards [e.two.near t ht,h.near t ht] with u hv hw
    have hh := hv.add hw
    rw [← he] at hh
    exact hh
  intro t ht
  rw [(hd t ht).deriv]
  exact (abs_add_le _ _).trans ((add_le_add (e.two.slope₂ t ht) (h.slope₂ t ht)).trans
    (by linarith only [hc]))

/-- These tests involve only the finite Taylor polynomials. The one-part-in-a-thousand
reserve covers all differentiations, including the transverse one. -/
structure Checks (p : Data) (n : ℕ) (K : ℝ) : Prop extends Small p where
  price : Two (N1 n K p.L p.degree p.H) (0.999*1.5e-17) (0.999*8e-15) (0.999*8.5e-12)
  partialX : One (N2 n K p.L p.degree p.H p.C) (0.999*1.2e-16) (0.999*2.5e-13)
  balance : One (N3 n K p.degree p.C p.B) (0.999*3.2e-17) (0.999*8e-14)

theorem Checks.budgets (h : Checks p n K) (hs : R.Covers n K) : p.Budgets n K := by
  refine ⟨recover_two h.price (first_error hs h.toSmall) ?_ ?_ ?_,
    recover_one h.partialX (second_error hs h.toSmall) ?_ ?_,
    recover_one h.balance (third_error hs h.toSmall).first ?_ ?_⟩ <;> norm_num

end SphericalCovering.AngularLoss.AngularBands.Polynomial
