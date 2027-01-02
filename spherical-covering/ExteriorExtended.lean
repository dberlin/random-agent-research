module

public import ExteriorArithmetic

@[expose] public section

/-! The formulas in `left.cpp` in variables `x=1/n`, `s=1-K/n`.
A trial has a fixed interval `[lo,hi]` in `y`, entropy slope `h` and
shift fraction `z`. We use both entropy comparisons and retain the
exact exponential secants. -/
noncomputable section
namespace SphericalCovering.ExteriorHigh.Weights.Arithmetic.Extended
open Real ChartGaussian ChartGaussian.Dirichlet LinkBounds ExteriorHigh.Localization

/-- All powers are taken at positive reciprocal dimension. -/
def power (x t r : ℝ) := (1+x*t)^(r/x)

def norm (x s : ℝ) := s/(1-x)
def scale (x s : ℝ) := (1-x)^3/(2*s*(1-s))
def slope (x s : ℝ) := (2*s-1)/(1-x)
def w (x s : ℝ) := 1/(1+x*(1-2*x)/(1-s))

def tilt (x s : ℝ) :=
  let f := 1+x*(5-12*x)
  let W := ((1-4*x^2)*(1+x))/f
  let r := f/((1-s)*(1+x)*(1+2*x))
  1/((1-W)*power x r ((1+x)/2)+W*(1+x*r))

def edge (x : ℝ) := x*(8*(1+4*x)/((1+x)*(1+2*x))+2/((1-2*x)*(1-3*x)))
def cube (x : ℝ) := 2*(1-x)^2*x*(3/(1+x)-1/(1-x))/((1-2*x)*(1-3*x))
def incident (x : ℝ) := x*(1-x)/(1-2*x)

def radius (x s : ℝ) :=
  let D := 1-x
  let l := 1-s
  let S := norm x s
  let b := S*(1+2*x)
  let bH := S^2*x/(l-S*x)
  let bP := (S*l/(l-S*x)+b)/exp 1
  let v := √(s*x)/l
  max (root (v*(b+2*bP)) (bH+b)) (root (2*v*(b+bP)) bH)/D

def kappa (x s : ℝ) := (1-x)/(4*(1-s)^2*(1+x)*(1+3*x))*power x (s/((1-s)*(1+x))) (1/2)

def vol (x s lo : ℝ) (j : Bool) :=
  let a := Vol.arg x j
  let f := Vol.frac x j
  let b := (norm x s-x*lo)*a/(1-s+(1-x)*x*lo)
  power x ((1-x)*lo/(1-s)) (-(1/2+2*x))*(1-f*(1-power x b (-(1/2+2*x))))

def target (x s hi : ℝ) :=
  (1-s)/(1-s+x)*(1-power x ((1-x)*hi/(1-s)) (-(1/2)))/hi

def H (x s h : ℝ) := if h ≤ 2.8 then 2+2*h*norm x s/3 else 6

def c (x s h : ℝ) := 1+4*h*(1-norm x s)
def c₃ (x s hi h : ℝ) := 2*h+2*(1-norm x s+x*hi)*h^2
def spread (x s hi : ℝ) := √(s*x*hi/(1-x))
def penalty (x s hi h z : ℝ) := H x s h*h^2*x/scale x s+
  max 0 (h^2*(1-z)*slope x s-4*h)*hi*x

def sigma (x s hi h z : ℝ) := scale x s*(c x s h*tilt x s-
  c₃ x s hi h*((norm x s+spread x s hi)*cube x)-penalty x s hi h z-h^2*edge x/4)

def rows (x s hi h z : ℝ) := scale x s*(c x s h*(w x s-x)-
  c₃ x s hi h*(spread x s hi+x*hi)-(8*h+2*h^2)*incident x-penalty x s hi h z)

def mixed (x s hi h : ℝ) := scale x s*(3*c₃ x s hi h*s)

def trial (x s lo hi h z : ℝ) : Band where
  lo := lo
  hi := hi
  h := h
  H := H x s h
  amount := z*scale x s*slope x s
  rate := (1-z)*scale x s*slope x s
  sigma := sigma x s hi h z
  rows := rows x s hi h z
  mixed := mixed x s hi h
  rV := max (vol x s lo true) (vol x s lo false)
  volume := kappa x s*(1+2*max (vol x s lo true) (vol x s lo false))/3

def loss (x : ℝ) (b : Band) := 2*(1-x)*b.volume - min (b.bot*b.rows) (b.top*b.rows) +
  x*(b.top*b.mixed)^2/(4*b.F)

def margin (x s : ℝ) (b : Band) := target x s b.hi - charge b.amount b.lo - b.top*b.rate -
  norm x s*max 0 (loss x b)

structure Meets (x s lo hi h z : ℝ) : Prop where
  low : 0 ≤ lo
  high : lo ≤ hi
  slope : 0 ≤ h
  frac : z ∈ Set.Icc (0:ℝ) 1
  ent : if h ≤ 2.8 then h*(2*s-norm x s) ≤ 2 else 1+2*h*s ≤ (27/10)^2
  var : 0 ≤ (trial x s lo hi h z).sigma
  vol : 0 ≤ (trial x s lo hi h z).rV
  variance : 0 < (trial x s lo hi h z).F
  gap : 0 < margin x s (trial x s lo hi h z)

variable {d : ℕ} {K lo hi h z : ℝ}
local notation "X" => LinkBounds.x d
local notation "S₀" => ExteriorHigh.s (d+1) K
local notation "N" => (d+1)
local notation "L" => (K/(d+1:ℝ))

variable (hd : 40 ≤ d) (hk : 0 < K)

lemma x_eq (d : ℕ) : 1/(d+1:ℕ) = (LinkBounds.x d : ℝ) := by simp [LinkBounds.x]
lemma ell (d : ℕ) (K : ℝ) : 1-ExteriorHigh.s (d+1) K = K/(d+1:ℝ) := by simp [s]
lemma D_eq (d : ℕ) : D (d+1) = 1-LinkBounds.x d := by
  unfold D LinkBounds.x;push_cast;field_simp

include hd

lemma norm_eq : norm X S₀ = 1-ExteriorHigh.a N K := by
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [norm,← D_eq,s,D,ExteriorHigh.a]
  push_cast
  rw [add_sub_cancel_right]
  field_simp;ring

lemma slope_eq : slope X S₀ = Band.slope d K := by
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [slope,← D_eq,s,D,Band.slope,ExteriorHigh.a]
  push_cast
  rw [add_sub_cancel_right]
  field_simp;ring

lemma scale_eq : scale X S₀ = C d K := by
  rw [C_eq (by omega),scale,← D_eq,ell]

lemma radius_eq : radius X S₀ = Localization.radius N K := by
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn : 0 < (d:ℝ)+1 := by positivity
  have he : norm X S₀ = Localization.S N K := by
    rw [norm_eq hd,ExteriorHigh.a,Localization.S]
    push_cast
    rw [add_sub_cancel_right]
    field_simp;ring
  have hb : b₀ N K = norm X S₀*(1+2*X) := by rw [b₀,he,← x_eq];ring
  have ht (A : ℝ) : L-A*X = (K-A)/((d:ℝ)+1) := by rw [LinkBounds.x];ring
  have h₁ : bh N K = (norm X S₀)^2*X/(1-S₀-norm X S₀*X) := by
    rw [bh,axis,he,ell,ht,LinkBounds.x]
    rw [mul_one_div,div_div_div_cancel_right₀ hn.ne']
  have h₂ : bp N K = (norm X S₀*(1-S₀)/(1-S₀-norm X S₀*X)+norm X S₀*(1+2*X))/exp 1 := by
    rw [bp,hb,axis,he,ell,ht]
    congr 2
    rw [← mul_div_assoc,div_div_div_cancel_right₀ hn.ne']
  rw [radius,Localization.radius,hb,h₁,h₂,ell,← D_eq]
  simp only [LinkBounds.x,Nat.cast_add,Nat.cast_one,mul_one_div]

private lemma simple_eq :
    edge X = (d+1:ℝ)*LinkBounds.edge d ∧ cube X = LinkBounds.cube d ∧
    incident X = LinkBounds.incident d := by
  have h₀ : (40:ℝ) ≤ d := by exact_mod_cast hd
  have h₁ : (0:ℝ) < d := by linarith
  have h₂ : (0:ℝ) < d-1 := by linarith
  have h₃ : (0:ℝ) < d-2 := by linarith
  have h₄ : 1-2*X = (d-1:ℝ)/(d+1:ℝ) := by unfold LinkBounds.x;field_simp;ring
  have h₅ : 1-3*X = (d-2:ℝ)/(d+1:ℝ) := by unfold LinkBounds.x;field_simp;ring
  have h₆ : 1-X = (d:ℝ)/(d+1:ℝ) := by unfold LinkBounds.x;field_simp;ring
  constructor
  · rw [edge,LinkBounds.edge,B₂,h₄,h₅,LinkBounds.x]
    field_simp;ring
  constructor
  · rw [cube,LinkBounds.cube,h₄,h₅,h₆,LinkBounds.x]
    field_simp;ring
  rw [incident,LinkBounds.incident,h₄,h₆,LinkBounds.x]
  field_simp

include hk

lemma w_eq : w X S₀ = LinkBounds.w d K := by
  have h₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hη : eta d K = K/d := by rw [eta,ExteriorHigh.a,Nat.cast_add,Nat.cast_one,add_sub_cancel_right];ring
  rw [w,LinkBounds.w,hη,ell,LinkBounds.x]
  congr 2
  field_simp;ring

lemma tilt_eq : tilt X S₀ = g₀ d K := by
  rw [g₀_eq (by omega) hk,tilt,ell,power,show 1+X*(5-12*X) = 1+5*X-12*X^2 by ring,
    show (1+X)/2/X = ((d:ℝ)+2)/2 by unfold LinkBounds.x;field_simp;ring]

omit hk hd in
lemma kappa_eq (g : Range N K K) : kappa X S₀ = Polynomial.kappa N K := by
  rw [Vol.kappa_eq g,kappa,power,ell,← D_eq,x_eq]
  push_cast
  rw [show (1:ℝ)/2/X = ((d:ℝ)+1)/2 by unfold LinkBounds.x;field_simp]
  congr 3
  ring

private lemma shape_eq (y : ℝ) (hy : 0 ≤ y) :
    shape N (atY N K y) = X*((norm X S₀-X*y)/(1-S₀+(1-X)*X*y)) := by
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn : 0 < (d:ℝ)+1 := by positivity
  rw [norm,← D_eq,ell,s,shape,atY,D,LinkBounds.x]
  push_cast
  rw [add_sub_cancel_right]
  field_simp;ring

omit hd in
private lemma atY_eq (y : ℝ) :
    1+X*((1-X)*y/(1-S₀)) = atY N K y/K := by
  rw [← D_eq,ell,LinkBounds.x,atY]
  field_simp

lemma vol_eq (j : Bool) (h₁ : 0 ≤ lo) : vol X S₀ lo j = Polynomial.ratio N K (atY N K lo) j := by
  have hn : (0:ℝ) < (d+1:ℕ) := by positivity
  rw [Polynomial.ratio,div_div_div_cancel_right₀ hn.ne',← atY_eq hk,
    Vol.frac_eq (by omega),shape_eq hd hk lo h₁,Vol.arg_eq (by omega),vol,power,power]
  have he : -(1/2+2*X)/X = Polynomial.p N-2 := by
    unfold LinkBounds.x Polynomial.p
    push_cast
    field_simp;ring
  simp only [x_eq,he,mul_div_assoc,div_mul_eq_mul_div,mul_assoc]

lemma target_eq : target X S₀ hi = gain N K hi := by
  rw [target,gain,Polynomial.theta,Polynomial.psi,power,← atY_eq hk,
    show -(1/2)/X = Polynomial.p N by unfold Polynomial.p LinkBounds.x;push_cast;field_simp]
  congr 2
  rw [ell,LinkBounds.x]
  field_simp

omit hk in
private lemma gap_eq : gap N K (atY N K hi) = X*hi := by
  have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [gap,atY,add_sub_cancel_left,D,LinkBounds.x]
  push_cast
  rw [add_sub_cancel_right]
  field_simp

omit hk in
private lemma c₃_eq : c₃ X S₀ hi h = coeff₃ d (atY N K hi) h := by
  rw [c₃,coeff₃,norm_eq hd,sub_sub_cancel,← gap_eq (K := K) hd]
  rw [gap,ExteriorHigh.a,ExteriorHigh.a]
  ring

private lemma penalty_eq (hkn : K < (d:ℝ)+1) (hh : 0 ≤ hi) :
    penalty X S₀ hi h z = P d K (atY N K hi) h (H X S₀ h) (z*scale X S₀*slope X S₀*hi) := by
  have hn : 0 < (d:ℝ)+1 := by positivity
  have h₀ : scale X S₀ = C d K := scale_eq hd
  have hr : 0 < X := by unfold LinkBounds.x;positivity
  have hp : 0 < peak d K := by
    unfold peak LinkBounds.scale eta
    have hd₀ : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hη : ExteriorHigh.a N K+1/d = K/d := by
      rw [ExteriorHigh.a];push_cast;rw [add_sub_cancel_right];ring
    rw [hη]
    have he : 0 < 1-ExteriorHigh.a N K := by
      rw [ExteriorHigh.a];push_cast;rw [add_sub_cancel_right]
      exact sub_pos.mpr ((div_lt_one hd₀).mpr (by linarith))
    positivity
  rw [penalty,P,h₀,add_comm,LinkBounds.omega,slopeLoss,← Band.slope,← slope_eq hd,gap_eq hd]
  congr 1
  let q := h^2*(1-z)*slope X S₀-4*h
  have he : h^2*(slope X S₀*(X*hi)-z*C d K*slope X S₀*hi/peak d K)-4*h*(X*hi) = q*hi*X := by
    unfold q C;field_simp
  rw [he]
  rcases le_total 0 q with hq|hq
  · rw [max_eq_right hq,max_eq_right (mul_nonneg (mul_nonneg hq hh) hr.le)]
  rw [max_eq_left hq,max_eq_left (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hq hh) hr.le),zero_mul,zero_mul]

omit hk in
private lemma spread_eq : spread X S₀ hi = Weights.spread N K (atY N K hi) := by
  rw [spread,Weights.spread,gap_eq hd,D_eq,mul_assoc]

omit hk in
theorem Meets.extended (g : Range N K K) (hs : 0.52 ≤ S₀) (m : Meets X S₀ lo hi h z) :
    (trial X S₀ lo hi h z).Extended d K := by
  have hk := zero_lt_one.trans g.lower
  have hn : K < (d:ℝ)+1 := by simpa using g.upper
  have hD : 0 < 1-X := by rw [← D_eq];exact d_pos g
  have hS : 0 < S₀ := g.spos
  have hl : 0 < 1-S₀ := by rw [ell];positivity
  have hp : 0 ≤ Extended.slope X S₀ := div_nonneg (by linarith) hD.le
  have hC : 0 < scale X S₀ := by unfold scale;positivity
  have h₁ : 0 ≤ hi := m.low.trans m.high
  obtain ⟨he,hc,hi'⟩ := simple_eq hd
  have ht : 0 ≤ 1-ExteriorHigh.a N K := by rw [← norm_eq hd];exact div_nonneg hS.le hD.le
  have hu : 1-ExteriorHigh.a N K ≤ 2*S₀ := by
    rw [← norm_eq hd,norm,div_le_iff₀ hD]
    have hx : X ≤ 1/2 := by unfold LinkBounds.x;field_simp;linarith [show (40:ℝ) ≤ d by exact_mod_cast hd]
    linarith only [mul_le_mul_of_nonneg_left hx hS.le]
  have hj : c X S₀ h = coeff₂ d K h := by rw [c,coeff₂,norm_eq hd,sub_sub_cancel]
  have hloss (b : Band) : loss X b = b.loss N := by
    rw [loss,Band.loss,D_eq,← x_eq]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  refine ⟨⟨m.low,mul_nonneg (mul_nonneg m.frac.1 hC.le) hp,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr m.frac.2) hC.le) hp,m.var,m.vol,?_,?_,?_,m.variance,?_⟩,
    ⟨m.slope,ht,hu,?_⟩,?_,?_,?_,?_,?_⟩
  · exact (vol_eq hd hk true m.low).symm.trans_le (le_max_left _ _)
  · exact (vol_eq hd hk false m.low).symm.trans_le (le_max_right _ _)
  · simp only [trial,Polynomial.cost,kappa_eq g,le_refl]
  · have hm := m.gap
    rw [margin,target_eq hd hk,hloss,norm,← D_eq] at hm
    exact hm
  · have ht := m.ent
    rw [← norm_eq hd]
    by_cases h' : h ≤ 2.8
    · rw [ite_eq_left h'] at ht
      exact .inl ⟨ht,by simp [trial,H,h']⟩
    rw [ite_eq_right h'] at ht
    exact .inr ⟨2,ht,by simp only [trial,H,ite_eq_right h'];norm_num⟩
  · rwa [← slope_eq hd]
  · simp only [trial,scale_eq hd,slope_eq hd]
    exact le_of_eq (by ring)
  · simp only [trial,sigma,G₁,hj,tilt_eq hd hk,c₃_eq hd,spread_eq hd,he,hc,penalty_eq hd hk hn h₁,
      scale_eq hd,width,norm_eq hd]
    exact le_of_eq (by ring)
  · simp only [trial,rows,G₂,hj,w_eq hd hk,c₃_eq hd,spread_eq hd,hi',penalty_eq hd hk hn h₁,
      scale_eq hd,drift,gap_eq hd]
    exact le_rfl
  simp only [trial,mixed,J₀,c₃_eq hd,scale_eq hd,le_refl]

end SphericalCovering.ExteriorHigh.Weights.Arithmetic.Extended
