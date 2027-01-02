module

public import ExteriorPolynomial
public import ExteriorReciprocal

@[expose] public section

/-! The undivided endpoint and the secant tests in (L10).
For an extended strip the positive secant is tested at the right end
of the y box, the exponential cost at the left end (including zero),
and the sign of the row coefficient determines which multiplier is used.
The volume correction is tested at the left end of the same box. -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.Arithmetic
open Module Real ChartGaussian ChartGaussian.Dirichlet
open Weights.Polynomial (theta psi constant cost ratio Budget)

variable {n d : ℕ} {K u : ℝ} {k : Coeff}

def y (n : ℕ) (K u : ℝ) := (n:ℝ)*gap n K u

def atY (n : ℕ) (K z : ℝ) := K+D n*z

lemma at_y (g : Range n K u) : atY n K (y n K u) = u := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.dim0
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  unfold atY y gap D
  field_simp;ring

lemma y_pos (g : Range n K u) (h : K < u) : 0 < y n K u := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.dim0
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  exact mul_pos hn (div_pos (sub_pos.mpr h) hd)

lemma d_pos (g : Range n K u) : 0 < D n :=
  div_pos (sub_pos.mpr (by exact_mod_cast g.dim)) (by exact_mod_cast g.dim0)

/-- Both trial types can use this normalized guard. The `u=K` branch
has no division by the excess. -/
structure Guard (n : ℕ) (K u : ℝ) (k : Coeff) : Prop where
  volume : k.V = constant n K u
  variance : 0 < k.F
  endpoint : u = K → k.P.shift = 0 ∧ 1 ≤ k.L
  interior : K < u → 0 < theta K * (1-psi n K u) / y n K u - (1-k.γ) / y n K u -
    k.γ * (1-k.L) / y n K u - s n K / D n * max 0 (k.loss n)

theorem Guard.pass (g : Range n K u) (p : Guard n K u k) : k.Pass n K (gap n K u) := by
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  have hk := zero_lt_one.trans g.lower
  refine ⟨p.variance,?_,?_⟩
  · intro h
    have hu := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hd.ne')
    obtain ⟨h₀,h₁⟩ := p.endpoint hu
    simpa [p.volume,constant,psi,hu,hk.ne',Coeff.γ,h₀] using h₁
  intro h
  have hu : K < u := sub_pos.mp (by simpa using (lt_div_iff₀ hd).mp h)
  have he := p.interior hu
  have hy := y_pos g hu
  field_simp at he
  rw [p.volume,constant,← y]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

/-! One monotone secant for the gain and one for the cost. -/
def gain (n : ℕ) (K z : ℝ) := theta K*(1-psi n K (atY n K z))/z

def charge (a z : ℝ) := if z = 0 then a else (1-exp (-a*z))/z

theorem gain_lower (g : Range n K u) {z : ℝ} (hu : K < u) (hz : y n K u ≤ z) :
    gain n K z ≤ theta K*(1-psi n K u)/y n K u := by
  have hy := y_pos g hu
  have hz₀ := hy.trans_le hz
  have hk := zero_lt_one.trans g.lower
  have hd := d_pos g
  have hp : Polynomial.p n ≤ 0 := by unfold Polynomial.p;linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht : 0 < atY n K z/K := by unfold atY;positivity
  have h := invPower_chord one_pos ht (div_nonneg hy.le hz₀.le) ((div_le_one hz₀).mpr hz) hp
  have he : (1-y n K u/z)*1+y n K u/z*(atY n K z/K) = u/K := by
    have he := at_y g
    unfold atY at he ⊢
    field_simp
    linarith only [congrArg (· * z) he,he]
  rw [he,one_rpow] at h
  have hθ : 0 < theta K := by unfold theta;positivity
  rw [gain,div_le_div_iff₀ hz₀ hy,psi,psi]
  field_simp at h
  linarith only [mul_le_mul_of_nonneg_left h hθ.le]

theorem charge_upper {l z a : ℝ} (hl : 0 ≤ l) (hlz : l ≤ z) (hz : 0 < z) :
    (1-exp (-a*z))/z ≤ charge a l := by
  rcases hl.eq_or_lt with h|h
  · rw [← h,charge,ite_eq_left rfl,div_le_iff₀ hz];linarith only [Real.add_one_le_exp (-a*z)]
  have ht (v : ℝ) : exp (-a*l)*(-a*v-(-a*l)+1) ≤ exp (-a*v) := by
    refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,add_sub_cancel]
  have h₀ := ht 0
  rw [mul_zero,exp_zero] at h₀
  rw [charge,ite_eq_right h.ne',div_le_div_iff₀ hz h]
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hlz),mul_le_mul_of_nonneg_left (ht z) hl]

/-- At a fixed `(n,K)` these are the scalar outputs of a trial on
`[lo,hi]`. The coefficients `sigma,rows,mixed` already include the
factor `C` in (L7); `amount=g*C*L`, `rate=(1-g)*C*L`. -/
structure Band where
  lo : ℝ
  hi : ℝ
  h : ℝ
  H : ℝ
  amount : ℝ
  rate : ℝ
  sigma : ℝ
  rows : ℝ
  mixed : ℝ
  volume : ℝ
  rV : ℝ

namespace Band
variable (b : Band)

def bot := exp (-b.amount*b.hi)
def top := exp (-b.amount*b.lo)
def F := b.bot*b.sigma-b.volume

def loss (n : ℕ) := 2*D n*b.volume - min (b.bot*b.rows) (b.top*b.rows) +
    (b.top*b.mixed)^2/(4*b.F*n)

def coeff (n : ℕ) (K u : ℝ) : Coeff where
  P := .entropy b.h b.H (b.amount*y n K u)
  L := 1-b.rate*y n K u
  Lσ := b.sigma
  Lρ := b.rows
  J := b.mixed
  V := constant n K u
  Vσ := b.volume
  Vρ := 2*D n*b.volume

/-- Finite box checks, including the two tilted volume comparisons at
`lo`. The formula for `loss` chooses the endpoint by the sign of `rows`. -/
structure Pass (n : ℕ) (K : ℝ) : Prop where
  nonneg : 0 ≤ b.lo
  amount : 0 ≤ b.amount
  rate : 0 ≤ b.rate
  sigma : 0 ≤ b.sigma
  rV : 0 ≤ b.rV
  row : ratio n K (atY n K b.lo) true ≤ b.rV
  residual : ratio n K (atY n K b.lo) false ≤ b.rV
  volume : cost n K b.rV ≤ b.volume
  variance : 0 < b.F
  gap : 0 < gain n K b.hi - charge b.amount b.lo - b.top*b.rate -
    s n K / D n * max 0 (b.loss n)

variable {b} (p : b.Pass n K) (g : Range n K u) (hy : y n K u ∈ Set.Icc b.lo b.hi)
include p hy

lemma Pass.bounds : (b.coeff n K u).γ ∈ Set.Icc b.bot b.top := by
  simp only [Coeff.γ,coeff,Trial.shift,bot,top,neg_mul,Set.mem_Icc,Real.exp_le_exp,neg_le_neg_iff]
  exact ⟨mul_le_mul_of_nonneg_left hy.2 p.amount,mul_le_mul_of_nonneg_left hy.1 p.amount⟩

lemma Pass.F : b.F ≤ (b.coeff n K u).F :=
  sub_le_sub_right (mul_le_mul_of_nonneg_right (p.bounds hy).1 p.sigma) _

include g

lemma Pass.loss : (b.coeff n K u).loss n ≤ b.loss n := by
  have hn : (0:ℝ) < n := by exact_mod_cast g.dim0
  have hγ : 0 ≤ (b.coeff n K u).γ := (exp_pos _).le
  have hF := p.variance
  have ht : 0 < b.top := exp_pos _
  have hrow : min (b.bot*b.rows) (b.top*b.rows) ≤ (b.coeff n K u).γ*b.rows := by
    rcases le_total 0 b.rows with h|h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (p.bounds hy).1 h)
    exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right (p.bounds hy).2 h)
  apply add_le_add (sub_le_sub le_rfl hrow)
  apply div_le_div₀ (sq_nonneg (b.top*b.mixed)) _ (by positivity : 0 < 4*b.F*n)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.F hy) (by norm_num)) hn.le)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ (p.bounds hy).2 _) (sq_nonneg _)

theorem Pass.guard : Guard n K u (b.coeff n K u) := by
  refine ⟨rfl,p.variance.trans_le (p.F hy),?_,?_⟩
  · intro he
    simp [Trial.shift,coeff,y,Weights.gap,he]
  intro hu
  have hp := y_pos g hu
  have h₁ := gain_lower g hu hy.2
  have h₂ : (1-(b.coeff n K u).γ)/y n K u ≤ charge b.amount b.lo := by
    simpa only [Coeff.γ,coeff,Trial.shift,neg_mul] using
      charge_upper (a := b.amount) p.nonneg hy.1 hp
  have h₃ : (b.coeff n K u).γ*(1-(b.coeff n K u).L)/y n K u ≤ b.top*b.rate := by
    change (b.coeff n K u).γ*(1-(1-b.rate*y n K u))/y n K u ≤ _
    rw [sub_sub_cancel,← mul_assoc,mul_div_cancel_right₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_right (p.bounds hy).2 p.rate
  exact p.gap.trans_le (sub_le_sub (sub_le_sub (sub_le_sub h₁ h₂) h₃)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (p.loss g hy)) (div_nonneg g.spos.le (d_pos g).le)))

theorem Pass.budget : Nonempty (Budget n K u (b.coeff n K u)) := by
  have hd := d_pos g
  have hv : atY n K b.lo ∈ Set.Icc K u := by
    refine ⟨le_add_of_nonneg_right (mul_nonneg hd.le p.nonneg),?_⟩
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy.1 hd.le)).trans_eq (at_y g)
  exact ⟨⟨b.rV,p.rV,_,hv,p.row,p.residual,le_rfl,p.volume,
    mul_le_mul_of_nonneg_left p.volume (by positivity : 0 ≤ 2*D n)⟩⟩

end Band
/-! Rational forms used by `Vol` in `left.cpp`. The variable `x`
here is the reciprocal dimension, and `row=true` denotes j=1. -/
namespace Vol

def e (x : ℝ) (row : Bool) := (1+4*x)*(1+5*x)*(if row then 1-x else 1)
def f (x : ℝ) := (1+6*x)*(1+7*x)
def num (x : ℝ) (row : Bool) :=
  if row then 1+x*(10-x*(27-20*x)) else 1+x*(15-20*x)
def num₂ (x : ℝ) (row : Bool) :=
  if row then 1+x*(29+x*(253-x*(1117-x*(1546-840*x))))
  else 1+x*(38+x*(475-x*(1378-840*x)))

def frac (x : ℝ) (row : Bool) := f x*(num x row)^2/(num₂ x row*e x row)
def arg (x : ℝ) (row : Bool) := num₂ x row/(num x row*f x)

theorem mean_eq (hn : 4 ≤ n) (row : Bool) :
    Polynomial.Ordinary.mean n row = num (1/n) row/e (1/n) row := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₀ := sub_pos.mpr hn₁
  have h₁ := sub_pos.mpr ((div_lt_one hn₀).mpr hn₁)
  cases row <;> simp [Polynomial.Ordinary.mean,e,num] <;> field_simp <;> ring

theorem second_eq (hn : 4 ≤ n) (row : Bool) :
    Polynomial.Ordinary.second n row = num₂ (1/n) row/(e (1/n) row*f (1/n)) := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have h₀ := sub_pos.mpr hn₁
  have h₁ := sub_pos.mpr ((div_lt_one hn₀).mpr hn₁)
  cases row <;> simp [Polynomial.Ordinary.second,e,f,num₂] <;> field_simp <;> ring

theorem arg_eq (hn : 4 ≤ n) (row : Bool) : Polynomial.argument n row = arg (1/n) row := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have he : e (1/n) row ≠ 0 := by
    have h₁ := sub_pos.mpr ((div_lt_one hn₀).mpr hn₁)
    cases row <;> simp only [e,Bool.false_eq_true,ite_true,ite_false] <;> positivity
  rw [Polynomial.argument,second_eq hn,mean_eq hn,arg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  calc
    _ = num₂ (1/n) row*((num (1/n) row)⁻¹*(f (1/n))⁻¹)*(e (1/n) row*(e (1/n) row)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ he];ring

theorem frac_eq (hn : 4 ≤ n) (row : Bool) :
    Polynomial.Ordinary.mean n row / Polynomial.argument n row = frac (1/n) row := by
  rw [arg_eq hn,mean_eq hn,frac,arg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

/-- `kappa` with the same normalization as the interval program. -/
theorem kappa_eq (g : Range n K u) :
    Polynomial.kappa n K = D n/(4*(K/n)^2*(1+1/n)*(1+3*(1/n))) *
      (1+(1/n)*s n K/((K/n)*(1+1/n)))^((n:ℝ)/2) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast g.dim0
  have hk := zero_lt_one.trans g.lower
  have hl : 0 < Polynomial.bar n K := by unfold Polynomial.bar;positivity
  have he : (K/n)/Polynomial.bar n K = (1+(1/n)*s n K/((K/n)*(1+1/n)))⁻¹ := by
    apply inv_injective
    rw [inv_inv,inv_div,Polynomial.bar,s]
    field_simp;ring
  have ht : 0 ≤ 1+(1/n)*s n K/((K/n)*(1+1/n)) := by have := g.spos;positivity
  rw [Polynomial.kappa,he,Real.inv_rpow ht,← Real.rpow_neg ht,Polynomial.p,neg_div,neg_neg]
  congr 1
  unfold D
  field_simp

end Vol

/-! Use (L7) only at the upper endpoint. In particular, the
shift in the definition of `omega` is varied with the parameter;
varying them independently would overestimate the cost. -/
namespace Band

open LinkBounds
variable {b : Band}

def slope (d : ℕ) (K : ℝ) := 1-2*ExteriorHigh.a (d+1) K-1/d

structure Extended (b : Band) (d : ℕ) (K : ℝ) : Prop extends Pass b (d+1) K where
  entropy : Entropy.Test (d+1) K b.h b.H
  slope : 0 ≤ Band.slope d K
  price : C d K * Band.slope d K ≤ b.amount + b.rate
  sigmaTest : b.sigma ≤ C d K*G₁ d K (atY (d+1) K b.hi) b.h b.H (b.amount*b.hi)
  rowTest : b.rows ≤ C d K*G₂ d K (atY (d+1) K b.hi) b.h b.H (b.amount*b.hi)
  mixTest : C d K*J₀ d K (atY (d+1) K b.hi) b.h ≤ b.mixed

variable (p : b.Extended d K) (hd : 4 ≤ d) (g : Range (d+1) K u)
    (hy : y (d+1) K u ∈ Set.Icc b.lo b.hi)
include p hd g hy

theorem Extended.inputs : LinkBounds.Inputs d K u (b.coeff (d+1) K u) := by
  let n := d+1
  let v := atY n K b.hi
  have hn : (0:ℝ) < n := by unfold n;positivity
  have ht : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hD : 0 < D n := d_pos g
  have ha : 0 < ExteriorHigh.a n K := div_pos (sub_pos.mpr g.lower)
    (sub_pos.mpr (by exact_mod_cast g.dim : (1:ℝ) < n))
  have hd₀ : 0 < 1-ExteriorHigh.a n K := sub_pos.mpr (g.mono.trans_lt g.lt_one)
  have hp : 0 < peak d K := div_pos (by positivity)
    (mul_pos hd₀ (add_pos ha (by positivity : (0:ℝ) < 1/d)))
  have hc : 0 < C d K := mul_pos hp (by unfold x;positivity)
  have hcub : 0 ≤ cube d := by
    have ht₀ : (4:ℝ) ≤ d := by exact_mod_cast hd
    unfold cube
    apply mul_nonneg (div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith)))
    exact sub_nonneg.mpr ((div_le_div_iff₀ ht (by positivity)).mpr (by linarith))
  have hgap : gap n K v = b.hi/n := by
    have h₁ : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
    rw [gap,show v = K+D n*b.hi from rfl,add_sub_cancel_left,D]
    field_simp
  have hu : 0 ≤ y n K u := mul_nonneg hn.le g.gap
  have hgv : y n K v = b.hi := by rw [y,hgap,mul_div_cancel₀ _ hn.ne']
  have hle : gap n K u ≤ gap n K v := by
    apply le_of_mul_le_mul_left _ hn
    exact hy.2.trans_eq hgv.symm
  have hsp : spread n K u ≤ spread n K v := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hle g.spos.le) hD.le)
  have hhv : 0 ≤ b.h := p.entropy.nonneg
  have h₃ : 0 ≤ coeff₃ d u b.h := add_nonneg (by positivity)
    (mul_nonneg (mul_nonneg (by norm_num) (ha.le.trans g.mono)) (sq_nonneg _))
  have h₄ : coeff₃ d u b.h ≤ coeff₃ d v b.h := by
    have hav : ExteriorHigh.a n u ≤ ExteriorHigh.a n v := by
      unfold ExteriorHigh.a
      rw [show u-1 = u-K+(K-1) by ring,show v-1 = v-K+(K-1) by ring,add_div,add_div]
      exact add_le_add_left hle _
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hav
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
  have h₅ : P d K u b.h b.H (b.amount*y n K u) ≤ P d K v b.h b.H (b.amount*b.hi) := by
    let t := b.h^2*(Band.slope d K - b.amount*n/peak d K)-4*b.h
    have hω (z : ℝ) : LinkBounds.omega d K z b.h (b.amount*y n K z) = max 0 (t*gap n K z) := by
      unfold LinkBounds.omega
      congr 1
      unfold t slopeLoss Band.slope y n
      ring
    rw [P,P,← hgv,hω,hω]
    apply add_le_add _ le_rfl
    rcases le_total 0 t with h|h
    · exact max_le_max le_rfl (mul_le_mul_of_nonneg_left hle h)
    rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg h g.gap)]
    exact le_max_left _ _
  refine ⟨hd,mul_nonneg p.slope g.gap,b.h,b.H,b.amount*y n K u,rfl,p.entropy,
    mul_nonneg p.amount hu,?_,?_,?_,?_⟩
  · change 1-b.rate*y n K u ≤ _
    have he : C d K*Band.slope d K*y n K u = peak d K*slopeLoss d K u := by
      rw [C,x,y,slopeLoss,Band.slope,show (d:ℝ)+1 = n by simp [n]]
      field_simp
      rfl
    linarith only [mul_le_mul_of_nonneg_right p.price hu,he]
  · refine p.sigmaTest.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    apply sub_le_sub _ le_rfl
    apply sub_le_sub _ h₅
    exact sub_le_sub le_rfl (mul_le_mul h₄ (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsp) hcub)
      (mul_nonneg g.width hcub) (h₃.trans h₄))
  · refine p.rowTest.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    apply sub_le_sub _ h₅
    apply sub_le_sub _ le_rfl
    exact sub_le_sub le_rfl (mul_le_mul h₄ (add_le_add hsp hle)
      (add_nonneg (Real.sqrt_nonneg _) g.gap) (h₃.trans h₄))
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 3)) g.spos.le) hc.le) p.mixTest

theorem Extended.checks : Polynomial.Checks g := by
  have h := p.inputs hd g hy
  exact ⟨b.coeff (d+1) K u,h.valid g,h.link g,p.toPass.budget g hy,(p.toPass.guard g hy).pass g⟩

end Band

/-! On the reciprocal strip it suffices to check the univariate
coefficient test once at `(n,K)`. We use the stronger row bound from
(L1) in place of `s+1/9`. -/
namespace Reciprocal
open LinkBounds (C Small g₀ x peak slopeLoss)
open Weights.Polynomial (kappa)

def rate (d : ℕ) (K : ℝ) := C d K * max 0 (Band.slope d K)
def row (d : ℕ) (K : ℝ) := C d K * Small.gain d K

def coeff (d : ℕ) (K u : ℝ) : Coeff where
  P := .reciprocal (2/5)
  L := 1-rate d K*y (d+1) K u
  Lσ := Small.c d K*C d K*g₀ d K
  Lρ := D (d+1)*row d K
  J := 0
  V := constant (d+1) K u
  Vσ := kappa (d+1) K
  Vρ := 2*D (d+1)*cost (d+1) K (psi (d+1) K u)

structure Pass (d : ℕ) (K : ℝ) : Prop where
  variance : kappa (d+1) K < Small.c d K*C d K*g₀ d K
  slope : rate d K ≤ s (d+1) K * (row d K - 2*kappa (d+1) K/3)
  intercept : rate d K + s (d+1) K * (2*kappa (d+1) K-row d K) <
    theta K * D (d+1)/(2*(K/(d+1:ℕ)))
  base : rate d K < theta K * D (d+1)/(2*(K/(d+1:ℕ))+2.18)

lemma secant (g : Range n K u) (hu : K < u) :
    psi n K u*(theta K*D n/(2*(K/n))) ≤ theta K*(1-psi n K u)/y n K u ∧
    theta K*D n/(2*(K/n)+(u-K)) ≤ theta K*(1-psi n K u)/y n K u := by
  have hn : (0:ℝ) < n := by exact_mod_cast g.dim0
  have hd : (1:ℝ) < n := by exact_mod_cast g.dim
  have hk := zero_lt_one.trans g.lower
  have hu₀ := hk.trans hu
  have hy := y_pos g hu
  have hp := sub_pos.mpr hu
  have hθ : 0 < theta K := by unfold theta;positivity
  have hb := one_add_mul_self_le_rpow_one_add
    (show -1 ≤ u/K-1 by linarith only [div_pos hu₀ hk])
    (show 1 ≤ (n:ℝ)/2 by
      have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := g.dim;omega)
      linarith)
  rw [add_sub_cancel] at hb
  have hf : 0 < psi n K u := by unfold psi;positivity
  have he : psi n K u * (u/K)^((n:ℝ)/2) = 1 := by
    rw [psi,Polynomial.p,← Real.rpow_add (div_pos hu₀ hk),neg_div,neg_add_cancel,Real.rpow_zero]
  have hc := (mul_le_mul_of_nonneg_left hb hf.le).trans_eq he
  have hd' := sub_pos.mpr hd
  have h₀ : y n K u*D n = u-K := by unfold y gap D;field_simp
  have h₁ : psi n K u * (u-K) ≤ 2*(K/n)*(1-psi n K u) := by
    field_simp at hc ⊢
    linarith only [hc]
  constructor
  · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hy]
    linarith only [mul_le_mul_of_nonneg_left h₁ hθ.le,congrArg (fun a => psi n K u*theta K*a) h₀]
  rw [div_le_div_iff₀ (by positivity) hy]
  linarith only [mul_le_mul_of_nonneg_left h₁ hθ.le,congrArg (theta K*·) h₀]

variable (p : Pass d K) (hd : 4 ≤ d) (hs : s (d+1) K ≤ 0.52)
    (g : Range (d+1) K u) (hy : ((d+1:ℕ)-1:ℝ)*gap (d+1) K u < 2.18)

include hd hs g in
lemma small : LinkBounds.Small d K u (coeff d K u) := by
  refine ⟨hd,hs,rfl,?_,le_rfl,?_,le_rfl⟩
  · change 1-rate d K*y (d+1) K u ≤ _
    have ht : max 0 (slopeLoss d K u) = max 0 (Band.slope d K) * gap (d+1) K u := by
      change max 0 (Band.slope d K * gap (d+1) K u) = _
      rcases le_total 0 (Band.slope d K) with h|h
      · rw [max_eq_right h,max_eq_right (mul_nonneg h g.gap)]
      rw [max_eq_left h,max_eq_left (mul_nonpos_of_nonpos_of_nonneg h g.gap),zero_mul]
    rw [rate,C,x,y,ht]
    push_cast
    apply le_of_eq
    field_simp
  change D (d+1)*row d K*(d+1:ℕ) ≤ _
  rw [D,row,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  apply le_of_eq
  field_simp

include p g hy in
lemma Pass.guard : Guard (d+1) K u (coeff d K u) := by
  let n := d+1
  have hd : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast g.dim)
  have hn : (0:ℝ) < n := by exact_mod_cast g.dim0
  have hk := zero_lt_one.trans g.lower
  have hD := d_pos g
  have hf : psi n K u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hk).mpr g.order)
    (by unfold Polynomial.p;linarith)
  refine ⟨rfl,?_,?_,?_⟩
  · simpa [coeff,Coeff.F,Coeff.γ,Trial.shift,sub_pos] using p.variance
  · intro hu; simp [coeff,Trial.shift,y,gap,hu]
  intro hu
  have hb := secant g hu
  have hr : u-K < 2.18 := by
    change (n-1:ℝ)*((u-K)/(n-1:ℝ)) < 2.18 at hy
    rwa [mul_div_cancel₀ _ hd.ne'] at hy
  have ht : rate d K < theta K*(1-psi n K u)/y n K u := by
    refine p.base.trans_le (le_trans ?_ hb.2)
    exact div_le_div_of_nonneg_left (mul_nonneg (by unfold theta;positivity) hD.le)
      (add_pos (by positivity) (sub_pos.mpr hu)) (add_le_add le_rfl hr.le)
  have hw : rate d K + s n K*(2*cost n K (psi n K u)-row d K) <
      theta K*(1-psi n K u)/y n K u := by
    have hpos : 0 < psi n K u := by have hu := hk.trans hu;unfold psi;positivity
    have h₁ := mul_le_mul_of_nonneg_left p.slope (sub_nonneg.mpr hf)
    have h₂ := mul_lt_mul_of_pos_left p.intercept hpos
    unfold cost
    unfold n at *
    linarith only [h₁,h₂,hb.1]
  have hp := y_pos g hu
  simp [Coeff.γ,coeff,Trial.shift,Coeff.loss,hp.ne']
  change s n K/D n * max 0 (2*D n*cost n K (psi n K u)-D n*row d K) <
    theta K*(1-psi n K u)/y n K u - rate d K
  rcases le_total (2*D n*cost n K (psi n K u)-D n*row d K) 0 with h|h
  · rw [max_eq_left h,mul_zero];exact sub_pos.mpr ht
  rw [max_eq_right h,show s n K/D n*(2*D n*cost n K (psi n K u)-D n*row d K) =
    s n K*(2*cost n K (psi n K u)-row d K) by
      rw [show 2*D n*cost n K (psi n K u)-D n*row d K =
        D n*(2*cost n K (psi n K u)-row d K) by ring,← mul_assoc,div_mul_cancel₀ _ hD.ne']]
  linarith only [hw]

include p hd hs g hy in
theorem Pass.checks : Polynomial.Checks g := by
  have h := small hd hs g
  exact ⟨coeff d K u,h.valid g,h.link g,⟨Budget.small (by omega) g le_rfl le_rfl le_rfl⟩,
    (p.guard g hy).pass g⟩

end Reciprocal

/-- A single scalar input on the reciprocal strip; an interval cover
by accepted (L10) boxes on the extended strip. -/
structure Inputs (d : ℕ) (K : ℝ) : Prop where
  small : s (d+1) K ≤ 0.52 → Reciprocal.Pass d K
  large : 0.52 < s (d+1) K → s (d+1) K ≤ ExteriorHigh.upper (d+1) →
    ∀ z ∈ Set.Icc 0 (Localization.radius (d+1) K), ∃ b : Band, b.Extended d K ∧ z ∈ Set.Icc b.lo b.hi

theorem Inputs.transfer (p : Inputs d K) (hd : 4 ≤ d) : Polynomial.Inputs (d+1) K where
  small hs _ g h := (p.small hs).checks hd hs g h
  large hs he _ g h := by
    obtain ⟨b,hb,hz⟩ := p.large hs he _ ⟨mul_nonneg (Nat.cast_nonneg _) g.gap,h⟩
    exact hb.checks hd g hz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}

theorem Inputs.strict [FiniteDimensional ℝ E] {B : Basis (Fin (d+1)) ℝ E}
    (p : Inputs d K) (hn : 41 ≤ d+1) (he : (exteriorCut (d+1) : ℝ)*(d+1:ℕ) ≤ 1000*K)
    (hs : SignedCondition B r) (hk : K = capParameter (d+1) r) (hk₁ : 1 < K)
    (hb : ∀ i, ‖B i‖ = 1) (hne : ¬RegularChamber B K) :
    regularPrice (d+1) K < price (basisForm B) :=
  (p.transfer (by omega)).strict hn he hs hk hk₁ hb hne

end SphericalCovering.ExteriorHigh.Weights.Arithmetic
