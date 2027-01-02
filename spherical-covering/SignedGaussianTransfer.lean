module

public import SignedGaussianTable
public import SignedGaussianFinite
public import SignedRegularShape

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianTransfer
open Real Set SignedGaussianCosts SignedGaussianKernel SignedUniform SignedUniformNormal
  SignedIntensityBounds SignedIntensity SignedPair SignedTangent

/-! The scale-free frame estimates. The symbols `T` and `t` denote the
radius-√n and unit thresholds, respectively. `x` is κ−1; using `W` avoids
a subtraction between two quantities of size n in the trace. -/

structure Root (n : ℕ) (K T : ℝ) : Prop where
  dim : 200 ≤ (n:ℝ)
  lower : 6 ≤ K
  upper : K < n
  start : 0 < T
  level : T ∈ band n
  root : H n T = K*L n T

def t (n : ℕ) (T : ℝ) := T/√(n:ℝ)
def c (n : ℕ) (T : ℝ) := 1-t n T^2
def d (n : ℕ) (K : ℝ) := (n-K:ℝ)/(n-1:ℝ)
def α (n : ℕ) := ((n:ℝ)-1)/n
def x (n : ℕ) (K : ℝ) := n*(K-1)/(n-K:ℝ)
def ell (n : ℕ) (T : ℝ) := c n T/T^2
def V (n : ℕ) (K T : ℝ) := (K-1)*(x n K*ell n T-1)
def W (n : ℕ) (K T : ℝ) := (K-1)/(K-1+V n K T)
def θ (n : ℕ) (K T : ℝ) := W n K T*V n K T/α n

variable {n : ℕ} {K T : ℝ} (h : Root n K T)
local notation "N" => (n:ℝ)
local notation "t₀" => t n T
local notation "c₀" => c n T
local notation "d₀" => d n K
local notation "x₀" => x n K
local notation "w" => W n K T
local notation "v" => V n K T
local notation "e" => ell n T
local notation "θ₀" => θ n K T
local notation "a₀" => α n

namespace Root
include h
lemma npos : 0 < N := by linarith [h.dim]
lemma ppos : 0 < N-1 := by linarith [h.dim]
lemma kpos : 0 < K-1 := by linarith [h.lower]
lemma high : 0 < N-K := sub_pos.mpr h.upper
lemma xpos : 0 < x₀ := div_pos (mul_pos h.npos h.kpos) h.high
lemma dpos : 0 < d₀ := div_pos h.high h.ppos
lemma apos : 0 < a₀ := div_pos h.ppos h.npos
lemma ale : a₀ ≤ 1 := (div_le_one h.npos).mpr (by linarith)
lemma tpos : 0 < t₀ := div_pos h.start (sqrt_pos.mpr h.npos)
lemma tlt : t₀ < 1 := (div_lt_one (sqrt_pos.mpr h.npos)).mpr h.level.2
lemma cpos : 0 < c₀ := by unfold c; nlinarith [h.tpos,h.tlt]
lemma epos : 0 < e := div_pos h.cpos (pow_pos h.start 2)

lemma tsq : N*t₀^2 = T^2 := by
  have hn := h.npos
  rw [t,div_pow,sq_sqrt hn.le,mul_div_cancel₀ _ hn.ne']

lemma xid : x₀+1 = (N-1)*K/(N-K) := by
  have := h.high
  unfold x
  field_simp
  ring

lemma xcoef : (K-1)*(N+x₀) = (N-1)*x₀ := by
  have := h.high
  unfold x
  field_simp
  ring

lemma root_ell : N+2*x₀+1 ≤ N*x₀*(x₀*e-1) ∧ N*x₀*(x₀*e-1) ≤ 2*(N+x₀+1) := by
  have hn := h.npos
  have ht := h.start
  have hx := h.xpos
  have he : e = 1/T^2-1/N := by
    unfold ell c
    field_simp
    linarith only [h.tsq]
  obtain ⟨hl,hu⟩ := root_bounds (by linarith [h.dim] : 3 < N) h.level
    (by linarith [h.lower] : 1 < K) h.upper h.root h.xid
  rw [he]
  rw [div_le_iff₀ (by positivity)] at hl
  rw [le_div_iff₀ (by positivity)] at hu
  field_simp at hl hu ⊢
  constructor <;> linarith only [hl,hu]

lemma V_bounds : 1 ≤ v ∧ v ≤ 2 := by
  have hn := h.npos
  have hp := h.ppos
  have hx := h.xpos
  have hk := h.kpos
  have hx' : 5 ≤ x₀ := by
    rw [x,le_div_iff₀ h.high]
    nlinarith only [h.lower,mul_nonneg hn.le (sub_nonneg.mpr h.lower)]
  have hv : N*(N+x₀)*v = (N-1)*(N*x₀*(x₀*e-1)) := by
    unfold V
    linear_combination N*(x₀*e-1)*h.xcoef
  have hs := h.root_ell
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < N*(N+x₀) by positivity)
    rw [hv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs.1 hp.le)
    nlinarith only [h.dim,hx',mul_nonneg (sub_nonneg.mpr h.dim) (sub_nonneg.mpr hx')]
  apply le_of_mul_le_mul_left _ (show 0 < N*(N+x₀) by positivity)
  rw [hv]
  refine le_trans (mul_le_mul_of_nonneg_left hs.2 hp.le) ?_
  linarith only [hx]

lemma vpos : 0 < v := zero_lt_one.trans_le h.V_bounds.1
lemma wpos : 0 < w := div_pos h.kpos (add_pos h.kpos h.vpos)
lemma wle : w ≤ 1 := (div_le_one (add_pos h.kpos h.vpos)).mpr (le_add_of_nonneg_right h.vpos.le)
lemma wlower : (K-1)/(K+1) ≤ w :=
  div_le_div_of_nonneg_left h.kpos.le (add_pos h.kpos h.vpos) (by linarith [h.V_bounds.2])
lemma whalf : 1/2 ≤ w := by
  refine le_trans ?_ h.wlower
  rw [div_le_div_iff₀ (by norm_num) (by linarith [h.lower])]
  linarith [h.lower]

lemma ew : x₀*e*w = 1 := by
  have hk := h.kpos
  have hv := h.vpos
  rw [W,mul_div_assoc',div_eq_iff (by positivity),V]
  ring

lemma e_formula : e = (1-K/N)*(K-1+v)/(K-1)^2 := by
  have hn := h.npos
  have hk := h.kpos
  have hh := h.high
  unfold V x
  field_simp
  ring

lemma e_bound : e ≤ 2/5 := by
  have hn := h.npos
  have hk := h.kpos
  have hi := div_nonneg (by linarith [h.lower] : 0 ≤ K) hn.le
  rw [h.e_formula,div_le_iff₀ (by positivity)]
  have hh := mul_le_of_le_one_left (add_pos h.kpos h.vpos).le (sub_le_self 1 hi)
  nlinarith only [hh,h.lower,h.V_bounds.2,sq_nonneg (K-6)]

lemma w_identity : w*v = (K-1)*(1-w) := by
  have hm := add_pos h.kpos h.vpos
  unfold W
  field_simp
  ring

lemma theta_id : a₀*θ₀ = w*v := mul_div_cancel₀ _ h.apos.ne'
lemma theta_pos : 0 < θ₀ := div_pos (mul_pos h.wpos h.vpos) h.apos

lemma theta_min {k u : ℝ} (hk : k ≤ K) (hk' : 1 < k) (hu : u ≤ v) (hu' : 0 < u) :
    (k-1)*u/(k-1+u) ≤ θ₀ := by
  have hk₀ := sub_pos.mpr hk'
  refine le_trans ?_ (le_div_iff₀ h.apos |>.mpr (mul_le_of_le_one_right
    (mul_pos h.wpos h.vpos).le h.ale))
  rw [W,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (add_pos h.kpos h.vpos)]
  linarith only [mul_nonneg (mul_nonneg hk₀.le h.kpos.le) (sub_nonneg.mpr hu),
    mul_nonneg (mul_nonneg hu'.le h.vpos.le) (sub_nonneg.mpr hk)]

lemma theta_lower : 5/6 ≤ θ₀ := by
  convert h.theta_min h.lower (by norm_num) h.V_bounds.1 zero_lt_one using 1
  norm_num

lemma theta_upper : θ₀*(N+2) ≤ 2*N := by
  have hn := h.npos
  have hx := h.xpos
  have hp := h.ppos
  have hh := h.root_ell
  have hw := h.wpos
  have hl : 1 ≤ N*(x₀*e-1) := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [hh.1,hx,hn]
  have hg : (x₀-2)*(N*(x₀*e-1)) ≤ 2*(N+x₀) := by linarith only [hh.2,hl]
  have hw' := mul_le_mul_of_nonneg_right hg hw.le
  have he : (x₀-2)*(N*(1-w)) ≤ 2*(N+x₀)*w := by
    linear_combination hw' - (x₀-2)*N*h.ew
  have hc := h.theta_id
  rw [h.w_identity,α,div_mul_eq_mul_div,div_eq_iff hn.ne'] at hc
  apply le_of_mul_le_mul_left _ (show 0 < (N-1)*(N+x₀) by positivity)
  linear_combination (N+x₀)*(N+2)*hc + N*(1-w)*(N+2)*h.xcoef +
    N*(N-1)*he

lemma theta_le : θ₀ ≤ 2 := by
  have hh := h.theta_upper
  exact le_of_mul_le_mul_right (by linarith [h.theta_pos]) h.npos

lemma c_balance : N*(1-d₀) = T^2 + θ₀*c₀ := by
  have hn := h.npos
  have hp := h.ppos
  have hx := h.xpos
  have hc := h.cpos
  have ht := h.start
  have htw : T^2 = w*x₀*c₀ := by
    have he := h.ew
    unfold ell at he
    field_simp at he
    linarith only [he]
  have he : N*c₀ = N-T^2 := by unfold c; linarith only [h.tsq]
  have ht' := h.theta_id
  rw [h.w_identity,α,div_mul_eq_mul_div,div_eq_iff hn.ne'] at ht'
  rw [d]
  field_simp
  have hx' : (K-N)*x₀ = -N*(K-1) := by
    have := h.high
    unfold x
    field_simp
    ring
  linear_combination (K-1)*(-he) - c₀*ht' + (K-N)*htw + w*c₀*hx'

lemma d_balance : d₀ = c₀*(1-θ₀/N) := by
  have hn := h.npos
  field_simp
  have he : N*c₀ = N-T^2 := by unfold c; linarith only [h.tsq]
  linarith only [h.c_balance,he]

lemma weight_upper : c₀/d₀ ≤ 1+2/N := by
  have hn := h.npos
  rw [div_le_iff₀ h.dpos,h.d_balance]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h.theta_upper h.cpos.le]

lemma weight_lower : 1+θ₀/N ≤ c₀/d₀ := by
  rw [le_div_iff₀ h.dpos,h.d_balance]
  linarith only [mul_nonneg h.cpos.le (sq_nonneg (θ₀/N))]

lemma tilt_eq : tilt n t₀ K = a₀*(T^2+c₀*w) := by
  have hn := h.npos
  have hk := h.kpos
  have hh := h.high
  have hp := h.ppos
  have ht := h.start
  have he := h.ew
  unfold x ell at he
  field_simp at he
  unfold SignedUniformNormal.tilt α
  field_simp
  apply mul_left_cancel₀ hn.ne'
  linear_combination (N-1)*K*h.tsq - he

lemma mean_clip : θ₀-1-a₀*w ≤ 3/N := by
  have he : a₀*θ₀ ≤ 2*w := by rw [h.theta_id,mul_comm]; exact mul_le_mul_of_nonneg_right h.V_bounds.2 h.wpos.le
  have hn := h.npos
  unfold α at he ⊢
  field_simp at he ⊢
  linarith only [he,h.theta_le,h.wle,mul_le_mul_of_nonneg_left h.wle hn.le]

lemma hazard_factor :
    (N-1)^2*K/(N^2*(K-1)) = a₀*(1+w*e) := by
  have hn := h.npos
  have hk := h.kpos
  have hh := h.high
  have hp := h.ppos
  have he := h.ew
  unfold x at he
  field_simp at he
  unfold α
  field_simp
  linarith only [he]

lemma ell_lo : 1-K/N ≤ e*(K-1) := by
  have he := h.ew
  have hn := h.npos
  have hk := h.kpos
  have hh := h.high
  unfold x at he
  field_simp at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h.wle
    (mul_nonneg (mul_nonneg hn.le hk.le) h.epos.le)]

lemma ell_hi : e*(K-1)*w ≤ 1 := by
  have he := h.ew
  have hn := h.npos
  have hh := h.high
  unfold x at he
  field_simp at he
  apply le_of_mul_le_mul_left _ hn
  linarith only [he,h.lower]

end Root

def upper (n : ℕ) (T B : ℝ) := √(t n T^2+c n T*B/n)
def left (n : ℕ) (T B : ℝ) := t n T/upper n T B
def right (n : ℕ) (T B : ℝ) := √(c n T*B/n)/upper n T B

variable {p : Data} {i : ℕ}

structure Cell (n : ℕ) (K T : ℝ) (p : Data) (i : ℕ) : Prop extends Root n K T where
  valid : p.Valid
  dimension : (p.N:ℝ) ≤ n
  prob : p.c.P ∈ Ioo (0:ℝ) 1
  lo : p.c.L i ≤ ell n T
  hi : ell n T ≤ p.c.R i
  lowerW : p.W.val ≤ W n K T
  lowerθ : p.θ.val ≤ θ n K T
  peaks : pairCoeff n ≤ p.D.val/((n:ℝ)-4) ∧ transversePeak n ≤ p.D.val

local notation "B" => p.c.B
local notation "ρ" => p.ρ
local notation "H₀" => p.H i
local notation "z" => SignedGaussianTransfer.upper n T B
local notation "l" => left n T B
local notation "r" => right n T B

namespace Cell
variable (u : Cell n K T p i)
include u

lemma blo : 2 ≤ B := u.valid.width
lemma bpos : 0 < B := by linarith [u.blo]
lemma bhi : B ≤ 7 := Band.Ble u.valid.band
lemma bdim : B < N := by linarith [u.bhi,u.dim]
lemma rhs_pos : 0 < c₀*B/N := div_pos (mul_pos u.cpos u.bpos) u.npos
lemma zpos : 0 < z := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) u.rhs_pos)
lemma zsq : z^2 = t₀^2+c₀*B/N :=
  sq_sqrt (add_nonneg (sq_nonneg _) u.rhs_pos.le)
lemma t_le : t₀ ≤ z := le_sqrt_of_sq_le (le_add_of_nonneg_right u.rhs_pos.le)
lemma stop : z < 1 := by
  have hn := u.npos
  have he := mul_lt_mul_of_pos_left u.bdim u.cpos
  have hs : c₀*B/N < c₀ := (div_lt_iff₀ hn).mpr he
  unfold c at hs
  exact (Real.sqrt_lt' zero_lt_one).mpr (by unfold c; linarith)
lemma lpos : 0 < l := div_pos u.tpos u.zpos
lemma rpos : 0 < r := div_pos (sqrt_pos.mpr u.rhs_pos) u.zpos
lemma circle : l^2+r^2 = 1 := by
  have hz := u.zpos
  rw [left,right,div_pow,div_pow,sq_sqrt u.rhs_pos.le,← add_div,← u.zsq]
  exact div_self (by positivity)

lemma radius : r^2 = B*l^2*e := by
  have ht := u.start
  have hn := u.npos
  have hz := u.zpos
  rw [left,right,div_pow,div_pow,sq_sqrt u.rhs_pos.le,ell]
  field_simp
  linear_combination -B*c₀*u.tsq

lemma lambda : l^2 = 1/(1+B*e) := by
  have hp := u.bpos
  have he := u.epos
  rw [eq_div_iff (by positivity)]
  linarith only [u.circle,u.radius]

lemma coeff : 0 ≤ l^2-r^2/(N-1) := by
  rw [sub_nonneg,div_le_iff₀ u.ppos,u.radius]
  have he : B*e ≤ 7*(2/5) := mul_le_mul u.bhi u.e_bound u.epos.le (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left (show B*e ≤ N-1 by linarith [u.dim]) (sq_nonneg l)]

lemma params : Parameters d₀ t₀ z p.c.a p.c.P l r :=
  ⟨u.dpos,u.tpos.le,u.stop,u.t_le,by unfold Band.a; positivity,u.prob,
    u.lpos,u.rpos,u.circle,(div_mul_cancel₀ _ u.zpos.ne').symm⟩

lemma strip : Strip n t₀ z B e :=
  ⟨u.tpos,by rw [u.zsq,add_sub_cancel_left]; rfl,
    by rw [u.tsq]; rfl,u.bpos,u.bdim⟩

lemma rho_le : 1/N ≤ ρ := one_div_le_one_div_of_le (Data.Npos u.valid) u.dimension
lemma rho_pos : 0 < ρ := Data.rho_pos u.valid
lemma rho_small : ρ ≤ 1/200 := Data.rho_le u.valid
lemma weight : c₀/d₀ ≤ 1+2*ρ := by
  exact u.weight_upper.trans (by rw [show 2/N = 2*(1/N) by ring]; gcongr; exact u.rho_le)

lemma survival : tailRate n t₀ z ≤ p.tail := by
  have hn := u.npos
  have hc := u.cpos
  have hp := u.bpos
  have hs : (z^2-t₀^2)/(1-t₀^2) = B/N := by
    rw [u.strip.width,show 1-t₀^2 = c₀ from rfl]
    field_simp
  rw [tailRate,hs,Data.tail,Data.rate,exp_le_exp]
  have hr := u.rho_le
  rw [div_le_iff₀ hn] at hr
  field_simp
  linarith only [hr]

lemma trace_eq :
    Tbound n d₀ l r (SignedUniformNormal.tilt n t₀ K) =
      c₀/d₀ * (a₀*θ₀+B*l^2-(l^2-1/N)*w) := by
  have hn := u.npos
  have hd := u.dpos
  have hp := u.ppos
  have ht := u.start
  have he : r^2*T^2 = B*l^2*c₀ := by
    rw [u.radius,ell]
    field_simp
  have hi : l^2-r^2/(N-1) = (l^2*N-1)/(N-1) := by
    field_simp
    linarith only [u.circle]
  rw [Tbound,u.tilt_eq,hi,α]
  field_simp
  linear_combination (N-1)*u.c_balance + N*he - N*T^2*u.circle

lemma lambda_order : l^2 ≤ H₀ := by
  have hb := u.bpos
  have hl : 0 ≤ p.c.L i := by unfold Band.L; positivity
  rw [u.lambda,Data.H]
  gcongr
  exact u.lo

lemma trace_bound : Tbound n d₀ l r (SignedUniformNormal.tilt n t₀ K) ≤ p.trace i := by
  have hp : 0 ≤ B-p.W.val := by linarith [u.blo,u.valid.ratio]
  have hρ := u.rho_pos
  have hw := p.W.nonneg
  have h₁ := u.lambda_order
  have h₂ := mul_le_mul_of_nonneg_right u.lowerW (sub_nonneg.mpr
    (show 1/N ≤ l^2 by
      have hi := u.coeff
      rw [sub_nonneg,div_le_iff₀ u.ppos] at hi
      rw [div_le_iff₀ u.npos]
      linarith only [hi,u.circle]))
  have ht : a₀*θ₀ ≤ 2 := by
    rw [u.theta_id]
    exact (mul_le_of_le_one_left u.vpos.le u.wle).trans u.V_bounds.2
  rw [u.trace_eq,Data.trace]
  have hc : 0 ≤ 2+B*H₀-(H₀-ρ)*p.W.val := by
    linarith only [mul_nonneg hp ((sq_nonneg _).trans h₁),mul_nonneg hρ.le hw]
  refine (mul_le_mul_of_nonneg_left ?_ (div_pos u.cpos u.dpos).le).trans
    (mul_le_mul_of_nonneg_right u.weight hc)
  linarith only [h₂,ht,mul_le_mul_of_nonneg_right u.rho_le hw,
    mul_le_mul_of_nonneg_left h₁ hp]

lemma clip_bound : Lbound n d₀ t₀ z (SignedUniformNormal.tilt n t₀ K) ≤ p.clip := by
  have hn := u.npos
  have hρ := u.rho_pos
  have hc := u.cpos
  have hr := Data.rate_pos u.valid
  have ht : 2 ≤ 1/p.rate := by
    rw [le_div_iff₀ hr,Data.rate]
    linarith only [hρ]
  have hb := sub_nonneg.mpr u.valid.threshold
  have hu : 0 ≤ B-p.θ.val+1/p.rate := by positivity
  have he : N-1-N*d₀-SignedUniformNormal.tilt n t₀ K = c₀*(θ₀-1-a₀*w) := by
    rw [u.tilt_eq,α]
    have ht' : c₀ = 1-t₀^2 := rfl
    field_simp
    linear_combination N*u.c_balance + N*ht' - u.tsq
  have htail : max 0 (N*(d₀-1+z^2)+2*(1-z^2)) ≤ c₀*(B-p.θ.val+1/p.rate) := by
    refine max_le (mul_nonneg hc.le hu) ?_
    have he₁ : N*z^2 = T^2+c₀*B := by
      rw [u.zsq,mul_add,u.tsq,mul_div_cancel₀ _ hn.ne']
    have he₂ : 1-z^2 ≤ c₀ := sub_le_sub_left (pow_le_pow_left₀ u.tpos.le u.t_le 2) _
    linarith only [he₁,he₂,u.c_balance,mul_le_mul_of_nonneg_left u.lowerθ hc.le,
      mul_le_mul_of_nonneg_left ht hc.le]
  have hs := mul_le_mul htail u.survival (exp_pos _).le (mul_nonneg hc.le hu)
  have hm : θ₀-1-a₀*w ≤ 3*ρ := u.mean_clip.trans (by
    rw [show 3/N = 3*(1/N) by ring]
    exact mul_le_mul_of_nonneg_left u.rho_le (by norm_num))
  have htt : 0 ≤ p.tail := (exp_pos _).le
  rw [Lbound,Data.clip,he]
  apply add_le_add_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u.weight
    (show 0 ≤ 3*ρ+(B-p.θ.val+1/p.rate)*p.tail by positivity))
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [hs,mul_le_mul_of_nonneg_left hm hc.le]) u.dpos.le

private lemma pair_factor :
    (N-1)*(1+N*t₀^2)/(N+1) * (r^2/(d₀*(1-t₀^2))) * (1-t₀^2) =
      c₀/d₀ * (B*(l^2*(1+e+1/N)) * ((N-1)/(N+1))) := by
  have hn := u.npos
  have hc := u.cpos
  have ht := u.start
  have hd := u.dpos
  have he : 1 + N*t₀^2 = T^2*(1+e+1/N) := by
    rw [u.tsq,ell,c]
    field_simp
    linarith only [u.tsq]
  rw [he,u.radius,show 1-t₀^2 = c₀ from rfl]
  unfold ell
  field_simp

private lemma pair_head : l^2*(1+e+1/N)*((N-1)/(N+1)) ≤ H₀*(1+p.c.L i/(1-3*ρ)) := by
  have hn := u.npos
  have hb := u.bpos
  have hr := u.rho_pos
  have hs : 0 < 1-3*ρ := by linarith [u.rho_small]
  have hl : 0 ≤ p.c.L i := by unfold Band.L; positivity
  have he := u.epos
  have hu : (1+e+1/N)*((N-1)/(N+1)) ≤ 1+e := by
    field_simp
    linarith only [hn,mul_pos hn he]
  have hw : l^2*(1+e) ≤ H₀*(1+p.c.L i) := by
    rw [u.lambda,Data.H]
    field_simp
    linarith only [mul_nonneg (show 0 ≤ B-1 by linarith [u.blo]) (sub_nonneg.mpr u.lo)]
  have hv : p.c.L i ≤ p.c.L i/(1-3*ρ) :=
    (le_div_iff₀ hs).mpr (mul_le_of_le_one_right hl (by linarith))
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg _)).trans (hw.trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hv _) (by unfold Data.H; positivity)))

private lemma pair_tail :
    1+(z^2-t₀^2)/(1-t₀^2)+2/(N-1) ≤ 1+B*ρ+2/((p.N:ℝ)-1) := by
  have hn := u.npos
  have hc := u.cpos
  have hp : 0 < (p.N:ℝ)-1 := by linarith [Data.dim u.valid]
  have he : (z^2-t₀^2)/(1-t₀^2) = B*(1/N) := by
    rw [u.strip.width,show 1-t₀^2 = c₀ from rfl]
    field_simp
  rw [he]
  have hb := u.bpos
  have hm := u.rho_le
  have hδ := u.dimension
  gcongr

private lemma pair_scale : N*pairCoeff n ≤ p.D.val/(1-4*ρ) := by
  have hn := u.npos
  have hm : 0 < N-4 := by linarith [u.dim]
  have hp : 0 < 1-4*ρ := by linarith [u.rho_small]
  refine (mul_le_mul_of_nonneg_left u.peaks.1 hn.le).trans ?_
  have hl : 1-4*ρ ≤ 1-4/N := by
    rw [show 4/N = 4*(1/N) by ring]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left u.rho_le (by norm_num)) _
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left p.D.nonneg hp hl)
  have hx := hp.trans_le hl
  field_simp

lemma pair_bound : Cbound n d₀ t₀ z r ≤ p.pair i := by
  have hn := u.npos
  have hb := u.bpos
  have hr := u.rho_pos
  have he := u.epos
  have hd := u.dpos
  have hc := u.cpos
  have hl : 0 ≤ p.c.L i := by unfold Band.L; positivity
  have hu : 0 ≤ H₀ := by unfold Data.H; positivity
  have hD := p.D.nonneg
  have hs : 0 < 1-3*ρ := by linarith [u.rho_small]
  have hm : 0 < (p.N:ℝ)-1 := by linarith [Data.dim u.valid]
  have hT : 0 ≤ p.tail := (exp_pos _).le
  have hq : 0 ≤ pairCoeff n :=
    (SignedPerp.cost_nonneg (by linarith [u.dim] : 5 < N-1)
      (by constructor <;> norm_num : (1/2:ℝ) ∈ Ioo 0 1)).trans
      (cost_bound (by linarith [u.dim]) (by constructor <;> norm_num))
  have ht : 0 ≤ 1+(z^2-t₀^2)/(1-t₀^2)+2/(N-1) := by
    have hp := u.ppos
    rw [u.strip.width,show 1-t₀^2 = c₀ from rfl]
    positivity
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left u.pair_head hb.le) u.pair_tail ht
    (by positivity)
  have h₂ := mul_le_mul u.peaks.2 u.survival (exp_pos _).le hD
  rw [Cbound,Data.pair]
  rw [show p.D.val*(1+2*ρ)/(1-4*ρ) = p.D.val/(1-4*ρ)*(1+2*ρ) by ring,mul_assoc (p.D.val/(1-4*ρ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u.pair_scale (by positivity))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right u.weight (by positivity))
  rw [← mul_assoc _ (1-t₀^2),u.pair_factor,show SignedIntensity.weight d₀ t₀ = c₀/d₀ from rfl]
  linear_combination c₀/d₀*h₁ + c₀/d₀*h₂

lemma trace_pos : 0 ≤ p.trace i := by
  have hr := u.rho_pos
  have hw := p.W.nonneg
  have hl : 0 ≤ p.c.L i := by unfold Band.L; positivity
  have hb := u.bpos
  have hu : 0 ≤ H₀ := by unfold Data.H; positivity
  unfold Data.trace
  apply mul_nonneg (by positivity)
  linarith only [mul_nonneg (show 0 ≤ B-p.W.val by linarith [u.blo,u.valid.ratio]) hu,
    mul_nonneg hr.le hw]

lemma clip_pos : 0 ≤ p.clip := by
  have hr := u.rho_pos
  have hs := sub_nonneg.mpr u.valid.threshold
  have ht := Data.rate_pos u.valid
  have he : 0 ≤ p.tail := (exp_pos _).le
  unfold Data.clip
  positivity

lemma pair_pos : 0 ≤ p.pair i := by
  have hr := u.rho_pos
  have hs : 0 < 1-3*ρ := by linarith [u.rho_small]
  have hs' : 0 < 1-4*ρ := by linarith [u.rho_small]
  have hm : 0 < (p.N:ℝ)-1 := by linarith [Data.dim u.valid]
  have hl : 0 ≤ p.c.L i := by unfold Band.L; positivity
  have hb := u.bpos
  have hu : 0 ≤ H₀ := by unfold Data.H; positivity
  have ht : 0 ≤ p.tail := (exp_pos _).le
  have hd := p.D.nonneg
  unfold Data.pair
  positivity

/-- Transport one verified row and its selected cell to the signed frame test. -/
def frame {y d₂ d₃ R₀ penalty Rf hf : ℝ}
    (hrow : SignedUniformNormal.Row p.c.N y p.c.d₁ d₂ d₃) (hsize : p.c.N ≤ p.N)
    (hwidth : √B/2 ≤ y)
    (hr : 1 ≤ Rf) (hr' : Rf ≤ c₀/d₀) (hh : 0 ≤ hf)
    (hh' : hf ≤ (N-1)^2*K/(N^2*(K-1)))
    (hnum : R₀ ≤ p.result i (Rf*hf*B/2*Band.sum u.valid.band i))
    (hprice : 1-p.c.P+p.c.a ≤ (1+p.c.a)*penalty) :
    SignedFrame.Test n d₀ t₀ R₀ penalty := by
  have ha : 0 ≤ p.c.a := by unfold Band.a; positivity
  have hn := u.npos
  have hQ : 0 ≤ (1-p.c.P)*p.trace i+p.pair i+p.c.a*p.clip :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr u.prob.2.le) u.trace_pos)
      u.pair_pos) (mul_nonneg ha u.clip_pos)
  rw [Data.result,le_div_iff₀ (by positivity)] at hnum
  have he : 1 ≤ N*ρ := by
    have hr₀ := u.rho_le
    rwa [div_le_iff₀ hn,mul_comm] at hr₀
  have hdim : (p.c.N:ℝ) ≤ n := (Nat.cast_le.mpr hsize).trans u.dimension
  refine SignedUniformNormal.frame (p.c.grid u.valid.band) hrow
    (Band.Nlo u.valid.band) hdim u.params u.strip u.level rfl (by linarith [u.lower]) u.root
    u.bhi hwidth (by unfold Band.L; positivity) u.lo u.hi hr hr' hh hh' u.coeff
    (Jf := Rf*hf*B/2*Band.sum u.valid.band i) le_rfl
    u.clip_bound u.pair_bound u.trace_bound ?_ hprice
  linarith only [mul_le_mul_of_nonneg_left hnum hn.le,mul_le_mul_of_nonneg_right he hQ]

end Cell

namespace Root
include h

lemma lowerW {k : ℝ} (hk : 1 < k) (hk' : k ≤ K) : (k-1)/(k+1) ≤ w := by
  refine le_trans ?_ h.wlower
  rw [div_le_div_iff₀ (by linarith) (by linarith [h.lower])]
  linarith only [hk']

lemma right_ell {k : ℝ} (hk : 1 < k) (hk' : k ≤ K) (hat : N ≤ 399) :
    e ≤ (1-k/399)*(k+1)/(k-1)^2 := by
  have hn := h.npos
  have hk₀ := sub_pos.mpr hk
  have hk₁ := h.kpos
  have hv := h.vpos
  have hr : 0 < 1-K/N := sub_pos.mpr ((div_lt_one hn).mpr h.upper)
  have he : 1-K/N ≤ 1-k/399 := by
    have : 0 < K := by linarith
    gcongr
  rw [h.e_formula,mul_div_assoc,mul_div_assoc]
  refine mul_le_mul he ?_ (by positivity) (hr.le.trans he)
  rw [show (K-1+v)/(K-1)^2 = 1/(K-1)+v/(K-1)^2 by field_simp,
    show (k+1)/(k-1)^2 = 1/(k-1)+2/(k-1)^2 by field_simp; ring]
  have := h.V_bounds.2
  gcongr

lemma left_ell {y V₀ M : ℝ} (hy : K ≤ y) (hn : M ≤ N) (hm : 0 < M)
    (hV : V₀ ≤ v) (hv : 0 ≤ V₀) : (1-y/M)*(y-1+V₀)/(y-1)^2 ≤ e := by
  have hn' := h.npos
  have hk := h.kpos
  have hk₀ : 0 < K := by linarith
  have hy₀ : 0 < y-1 := by linarith
  have hy₁ : 0 < y := by linarith
  have hv' := h.vpos
  have he : 1-y/M ≤ 1-K/N := by gcongr
  have hr : 0 < 1-K/N := sub_pos.mpr ((div_lt_one hn').mpr h.upper)
  rw [h.e_formula,mul_div_assoc,mul_div_assoc]
  refine mul_le_mul he ?_ (by positivity) hr.le
  rw [show (K-1+v)/(K-1)^2 = 1/(K-1)+v/(K-1)^2 by field_simp,
    show (y-1+V₀)/(y-1)^2 = 1/(y-1)+V₀/(y-1)^2 by field_simp]
  gcongr

lemma ratio_lower {k V₀ : ℝ} (hk : 1 < k) (hk' : k ≤ K) (hV : V₀ ≤ v)
    (hv : 0 < V₀) (hn : N ≤ 399) :
    1+(k-1)*V₀/((k-1+V₀)*399) ≤ c₀/d₀ := by
  have ht := h.theta_min hk' hk hV hv
  have hθ := h.theta_pos
  have hp := sub_pos.mpr hk
  have hn' := h.npos
  refine le_trans ?_ h.weight_lower
  rw [← div_div]
  gcongr

lemma height_lower {y M : ℝ} (hy : K ≤ y) (hm : 200 ≤ M) (hn : M ≤ N) :
    (1-1/M)^2*y/(y-1) ≤ (N-1)^2*K/(N^2*(K-1)) := by
  have hn' := h.npos
  have hk := h.kpos
  have hm' : 0 < M := by linarith
  have hy' : 0 < y-1 := by linarith
  have hf : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_one hm').mpr (by linarith))
  have he : 1-1/M ≤ 1-1/N := by gcongr
  have hr : y/(y-1) ≤ K/(K-1) := by rw [div_le_div_iff₀ hy' hk]; linarith
  rw [mul_div_assoc,show (N-1)^2*K/(N^2*(K-1)) = (1-1/N)^2*(K/(K-1)) by field_simp]
  exact mul_le_mul (pow_le_pow_left₀ hf he 2) hr (div_nonneg (by linarith) hy'.le) (sq_nonneg _)

end Root

namespace Finite
open SignedGaussianFinite

def price (b : Box) := (1-b.grid.band.P+b.grid.band.a)/(1+b.grid.band.a)
def value (b : Box) := ((b.price:ℝ)+4)/10000000

variable {b : Box}

theorem V_min (hb : b ∈ rows) : 1.45 ≤ b.V := by
  have hv : rows.all (fun b => decide (145000000 ≤ b.v)) := by decide +kernel
  have hh : 145000000 ≤ b.v := of_decide_eq_true (List.all_eq_true.mp hv b hb)
  rw [Box.V,le_div_iff₀ (by norm_num)]
  linarith only [show (145000000:ℝ) ≤ b.v by exact_mod_cast hh]

theorem grid_shape (b : Box) :
    b.grid.band.P ∈ Ioo (0:ℝ) 1 ∧
    b.grid.band.N = 200 ∧ b.grid.band.d = 152 ∧
    √b.grid.band.B/2 ≤ 1.275 := by
  rw [Band.B,Real.sqrt_sq (by positivity)]
  unfold Box.grid
  split_ifs <;>
    norm_num [grid7,grid9,grid13,grid20,grid32,SignedGaussianGrid7.band,
      SignedGaussianGrid9.band,SignedGaussianGrid13.band,SignedGaussianGrid20.band,
      SignedGaussianGrid32.band,Band.P]

theorem k_min (hb : b ∈ rows) : 7 ≤ b.k := by
  have hh := (Box.range (checked hb)).start
  rw [Box.k,le_div_iff₀ (by norm_num)]
  linarith only [show (28:ℝ) ≤ b.first by exact_mod_cast hh]

/-- The projected coordinate is exactly the regular-cone reference;
this converts square certificates directly to the required box input. -/
theorem reference {m : ℕ} (h : Root (m+1) K T) :
    V (m+1) K T ∈ Icc (1:ℝ) m ∧ SignedRegularCone.H m K (V (m+1) K T) = 1/K := by
  have hr : SignedRegularCone.Range m K := ⟨by linarith [h.dim],by linarith [h.lower],h.upper⟩
  obtain ⟨Y,hY,he,hX,_⟩ := SignedRegularCone.reference hr h.level h.start h.root
  have hn := h.npos
  have hk := h.kpos
  have hnk := sub_pos.mpr h.upper
  have ht := h.start
  have hm := hr.hp
  have hy : 0 < Y := by linarith [hY.1]
  have hs := SignedRegularCone.X_sq hr hy.le
  rw [hX] at hs
  have hc := h.e_formula
  unfold ell c at hc
  rw [show (t (m+1) T)^2 = T^2/((m+1:ℕ):ℝ) from
    (eq_div_iff hn.ne').mpr (by rw [mul_comm,h.tsq])] at hc
  unfold AngularLoss.regularA AngularLoss.regularD at hs
  push_cast at hs hc hn hnk
  rw [add_sub_cancel_right] at hs
  field_simp at hs hc
  have hv : V (m+1) K T = Y := by
    apply mul_left_cancel₀ (mul_pos (sq_pos_of_pos ht) hnk).ne'
    linarith only [hs,hc]
  rw [hv]
  exact ⟨hY,he⟩

lemma certificate {m : ℕ} (h : Root (m+1) K T) (hk : 7 ≤ K) {S U : ℝ}
    (hc : SignedRegularMoments.Certificate m K (SignedRegularMoments.sq S) U) :
    S-√U-U/7 ≤ V (m+1) K T := by
  have hr : SignedRegularCone.Range m K := ⟨by linarith [h.dim],by linarith [h.lower],h.upper⟩
  exact SignedRegularMoments.reference_lower hr (SignedRegularShape.shape hr (by norm_num) hk)
    le_rfl (reference h).1 (reference h).2 hc

theorem angle (h : Root n K T) (hb : b ∈ rows) (hv : b.V ≤ v) : 1 ≤ θ₀ := by
  refine le_trans ?_ (h.theta_min h.lower (by norm_num) ((V_min hb).trans hv) (by norm_num))
  norm_num

/-- The only additional shape input in the finite frame test is the
certified lower bound on V. -/
def frame (h : Root n K T) (hb : b ∈ rows)
    (hn : b.N ≤ n) (hn' : n ≤ 399)
    (hk : b.k ≤ K) (hu : K ≤ b.u) (hv : b.V ≤ v) :
    SignedFrame.Test n d₀ t₀ (value b) (price b) := by
  have ht := checked hb
  have hr := Box.range ht
  have hm : (200:ℝ) ≤ b.N := by exact_mod_cast hr.dim
  have hm' : (b.N:ℝ) ≤ n := by exact_mod_cast hn
  have hb₀ := V_min hb
  have hV : 0 < b.V := by linarith
  have hk₀ : 1 < b.k := by linarith [k_min hb]
  have htop : N ≤ 399 := by exact_mod_cast hn'
  have hg := Box.choose ht (h.left_ell hu hm' (by linarith) hv hV.le)
    (h.right_ell hk₀ hk htop)
  let j := Classical.choose hg
  have hlo : b.grid.band.L j ≤ e := (Classical.choose_spec hg).2.2.1
  have hhi : e ≤ b.grid.band.R j := (Classical.choose_spec hg).2.2.2.1
  have hvalue : value b ≤ b.lower j := (Classical.choose_spec hg).2.2.2.2
  have shape := grid_shape b
  have hc : Cell n K T b.data j := by
    refine ⟨h,Box.data_valid hr,hm',shape.1,hlo,hhi,?_,?_,?_⟩
    · rw [Box.W_eq hr]; exact h.lowerW hk₀ hk
    · change (1:F).val ≤ θ₀
      rw [F.val_one]
      exact angle h hb hv
    have he : b.data.D.val = 0.246 := by norm_num [Box.data]
    rw [he]
    exact peakB h.dim
  have hrow : SignedUniformNormal.Row (b.grid.band.N:ℝ) 1.275 b.grid.band.d₁ 0.245 1.02 := by
    rw [shape.2.1,Band.d₁,shape.2.2.1]
    convert rowB using 1; norm_num
  have hsize : b.grid.band.N ≤ b.N := by rw [shape.2.1]; exact hr.dim
  refine Cell.frame hc hrow hsize shape.2.2.2
    (Rf := b.ratio.val) (hf := b.height.val) ?_ ?_ b.height.nonneg ?_ ?_ ?_
  · rw [Box.ratio_eq hr]
    have := sub_pos.mpr hk₀
    exact le_add_of_nonneg_right (by positivity)
  · rw [Box.ratio_eq hr]
    exact h.ratio_lower hk₀ hk hv hV htop
  · rw [Box.height_eq hr]
    exact h.height_lower hu hm hm'
  · unfold Box.lower at hvalue
    rw [Box.β,F.val_mul] at hvalue
    exact hvalue
  · change 1-b.grid.band.P+b.grid.band.a ≤ (1+b.grid.band.a)*price b
    have ha : 0 ≤ b.grid.band.a := by unfold Band.a; positivity
    unfold price
    rw [mul_div_cancel₀ _ (by positivity : (1:ℝ)+b.grid.band.a ≠ 0)]

def of_certificate {m : ℕ} (h : Root (m+1) K T) (hb : b ∈ rows)
    (hn : b.N ≤ m+1) (hn' : m+1 ≤ 399) (hk : b.k ≤ K) (hu : K ≤ b.u) {S U : ℝ}
    (hc : SignedRegularMoments.Certificate m K (SignedRegularMoments.sq S) U)
    (hs : b.V ≤ S-√U-U/7) :
    SignedFrame.Test (m+1) (d (m+1) K) (t (m+1) T) (value b) (price b) :=
  frame h hb hn hn' hk hu (hs.trans (certificate h ((k_min hb).trans hk) hc))

end Finite

namespace Large
open SignedGaussianTable SignedGaussianGridA

def value (k : ℝ) := ((select k).target:ℝ)/10000000

lemma width (k : ℝ) : (select k).band.P ∈ Ioo (0:ℝ) 1 ∧ √(select k).band.B/2 ≤ 1.25 := by
  rw [Band.B,sqrt_sq (by positivity)]
  unfold select
  split_ifs <;> norm_num [row6,row8,row15,row30,row50,Row.band,Band.P]

lemma coef {k : ℝ} (h : Root n K T) (hk : 6 ≤ k) (hK : k ≤ K) :
    (costs (select k)).W.val ≤ w := by
  refine le_trans ?_ (h.lowerW (by linarith : 1 < k) hK)
  rw [le_div_iff₀ (by linarith : 0 < k+1)]
  unfold select
  split_ifs <;> norm_num [costs,row6,row8,row15,row30,row50] <;> linarith

lemma ell_range {k : ℝ} (h : Root n K T) (hk : 6 ≤ k) (hK : k ≤ K)
    (hn : 400 ≤ N) :
    1-K/400 ≤ e*(K-1) ∧ e*(K-1)*(costs (select k)).W.val ≤ 1 := by
  have h₁ : 0 < K := by linarith
  exact ⟨le_trans (by gcongr) h.ell_lo,
    (mul_le_mul_of_nonneg_left (coef h hk hK) (mul_pos h.epos h.kpos).le).trans h.ell_hi⟩

lemma height_bound {k : ℝ} (h : Root n K T) (hk : 6 ≤ k) (hK : k ≤ K)
    (hn : 400 ≤ N) (hl : (select k).band.L i ≤ e) :
    (factor (select k) i).val ≤ (N-1)^2*K/(N^2*(K-1)) := by
  have hn₀ := h.npos
  have hw := (costs (select k)).W.nonneg
  have hl₀ : 0 ≤ (select k).band.L i := by unfold Band.L; positivity
  have ha : 1-1/400 ≤ a₀ := by
    rw [α,le_div_iff₀ hn₀]
    linarith
  rw [factor_eq,h.hazard_factor]
  exact mul_le_mul ha (add_le_add_right
    (mul_le_mul (coef h hk hK) hl hl₀ h.wpos.le) _) (by positivity) h.apos.le

/-- Unbounded band transfer. The box start selects the row, including
the unbounded last band; no additional V estimate is needed. -/
def frame {k : ℝ} (h : Root n K T) (hn : 400 ≤ N) (hk : 6 ≤ k)
    (hK : k ≤ K) (hu : K ≤ SignedGaussianTable.upper k ∨ 50 ≤ k) :
    SignedFrame.Test n d₀ t₀ (value k) 0.65 := by
  obtain ⟨hl,hr⟩ := ell_range h hk hK hn
  have hg := SignedGaussianTable.choose hk hK hu h.epos.le hl hr
  let j := Classical.choose hg
  have hlo : (select k).band.L j ≤ e := (Classical.choose_spec hg).2.2.1
  have hhi : e ≤ (select k).band.R j := (Classical.choose_spec hg).2.2.2.1
  have hvalue : value k ≤ bound (select k) (table k).valid j := (Classical.choose_spec hg).2.2.2.2
  have shape := width k
  have hc : Cell n K T (costs (select k)) j := by
    refine ⟨h,(table k).valid,?_,shape.1,hlo,hhi,coef h hk hK,?_,?_⟩
    · change ((400:ℕ):ℝ) ≤ n
      exact_mod_cast hn
    · convert h.theta_lower using 1
      norm_num [costs]
    have he : (costs (select k)).D.val = 0.244 := by norm_num [costs]
    rw [he]
    exact peakA hn
  have hrow : SignedUniformNormal.Row ((select k).band.N:ℝ) 1.25
      (select k).band.d₁ 0.247 1.008 := by
    convert rowA using 1 <;> norm_num [Row.band,Band.d₁]
  refine Cell.frame hc hrow le_rfl shape.2 (Rf := 1) (hf := (factor (select k) j).val)
    le_rfl ?_ (F.nonneg _) (height_bound h hk hK hn hlo) ?_ ?_
  · exact le_trans (le_add_of_nonneg_right (div_pos h.theta_pos h.npos).le) h.weight_lower
  · rw [one_mul]; exact hvalue
  have ha : 0 ≤ (select k).band.a := by unfold Band.a; positivity
  have hh := (table k).price
  rw [div_le_iff₀ (by positivity),mul_comm (0.65:ℝ)] at hh
  exact hh

/-- Pointwise version of the large-dimension row selection. -/
def at_root (h : Root n K T) (hn : 400 ≤ N) :
    SignedFrame.Test n d₀ t₀ (value K) 0.65 := by
  refine frame h hn h.lower le_rfl ?_
  unfold SignedGaussianTable.upper
  split_ifs <;> first | exact le_total K 50 | left; linarith

end Large
end SphericalCovering.SignedGaussianTransfer
