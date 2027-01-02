module

public import SignedUniformNormal
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedGaussianKernel
open Real Set SignedIntensityBounds SignedUniform SignedUniformNormal SignedIntensity

/-! Shared directed arithmetic for the Gaussian frame tables.  The lattice
clears both grids and both strip scales. The only expensive operations in
a cell certificate are small powers and divisions of natural numbers. -/

structure Band where
  b : ℕ
  prob : ℕ
  charge : ℕ
  N : ℕ
  d : ℕ
  G : ℕ
  height : ℕ

def S : ℕ := 6144000000000

namespace Band
variable (c : Band)

def B : ℝ := ((c.b:ℝ)/100)^2
def P : ℝ := c.prob/100
def a : ℝ := c.charge/1000
def d₁ : ℝ := c.d/100
def L (i : ℕ) : ℝ := i/(c.G:ℝ)
def R (i : ℕ) : ℝ := c.L (i+1)
def z (j : ℕ) : ℝ := j/(c.height:ℝ)
def A := c.charge*(S/1000)
def H := 20000*c.height
def scale := S/(10000*c.height)
def edge := S/(10000*c.height*c.G)
def rad := S/(10000*c.height*c.N)

structure Valid : Prop where
  dim : 200 ≤ c.N
  prob : c.prob ≤ 100
  clip : c.d ≤ 100*c.N
  width : c.b ≤ 255
  size : c.height = 2048 ∨ c.height = 1280
  cells : 0 < c.G
  strip : c.scale*(10000*c.height) = S
  edge : c.edge*(10000*c.height*c.G) = S
  rad : c.rad*(10000*c.height*c.N) = S

def grid (hc : c.Valid) : Mesh 0 1 where
  size := c.height
  node := c.z
  left := by simp [z]
  right := by
    have hp : 0 < c.height := by rcases hc.size with h|h <;> omega
    unfold z
    exact div_self (by positivity)
  mono := fun j k hj => by unfold z; gcongr

def M : ℕ := 42908324659200*S^19*100000000
def F : ℕ := 355687428096000*c.H^17

def step (v k : ℕ) := (k*k+v*S)/(2*k)+1
def top (v : ℕ) := step v (step v (step v (step v ((S+v)/2))))
def bot (v : ℕ) := max 1 (v*S/top v)
def posArg (i j : ℕ) := S+c.b^2*c.edge*i*j
def negArg (j : ℕ) := S-c.b^2*c.rad*(j+1)
def right (r j : ℕ) := top (c.posArg (r+1) (j+1))
def high (i j : ℕ) := c.b*(c.height-j)*S^3/
    (100*c.height*(bot (c.posArg i c.height)+bot (c.posArg i j))*bot (c.negArg j))+1
def low (r j : ℕ) := c.b*(c.height-(j+1))*S^2/
    (100*c.height*(top (c.posArg (r+1) c.height)+c.right r j))

def po (y : ℕ) := 42908324659200*y*S^18+1072708116480*y^5*S^14+12415603200*y^9*S^10+
  71628480*y^13*S^6+244530*y^17*S^2
def mo (y : ℕ) := 7151387443200*y^3*S^16+127703347200*y^7*S^12+1015822080*y^11*S^8+4434144*y^15*S^4
def leftC (y : ℕ) := (100-c.prob)*((42908324659200*S^19*50000000+39894229*mo y)-39894229*po y)*S/(100*M)
def rightC (y : ℕ) := c.prob*(100*c.N-c.d)*39894228*(po y-(mo y+12155*y^19))*S/(10000*c.N*M)
def level (l r j : ℕ) := min (c.leftC (c.high l j)) (c.rightC (c.low r j))
def env (v : ℕ) := if 2*v ≤ c.A then v else (4*c.A*v-c.A^2)/(4*v)

def ep (x : ℕ) := c.F+177843714048000*x^2*c.H^15+14820309504000*x^4*c.H^13+
    494010316800*x^6*c.H^11+8821612800*x^8*c.H^9+98017920*x^10*c.H^7+
    742560*x^12*c.H^5+4080*x^14*c.H^3+17*x^16*c.H
def em (x : ℕ) := 355687428096000*x*c.H^16+59281238016000*x^3*c.H^14+2964061900800*x^5*c.H^12+
    70572902400*x^7*c.H^10+980179200*x^9*c.H^8+8910720*x^11*c.H^6+57120*x^13*c.H^4+272*x^15*c.H^2+x^17

def wd (v : ℕ) := 4*c.N*S*(c.N*S-v)
def wg (v : ℕ) := c.wd v - v*(2*c.N*S+(c.N-1)*v)
def term (l r j : ℕ) :=
  let x := c.b^2*(j+1)
  let v := x*c.scale
  (c.ep x-c.em x)*c.wg v*c.env (c.level l r j)*S/(c.F*c.wd v*c.right r j)

def block (l r : ℕ) : ℕ → ℕ → ℕ
  | 0, j => c.term l r j
  | k+1, j => block l r k j + block l r k (j+2^k)

def total (l r : ℕ) := if c.height = 2048 then c.block l r 11 0
  else c.block l r 10 0+c.block l r 8 1024

variable {c : Band} {x y : ℝ} {i j l r : ℕ}

/-! The two one-sided normal polynomials integrate consecutive Taylor
bounds. They remain valid even after rounding the argument outwards. -/

def T (k : ℕ) (x : ℝ) := ∑ i ∈ Finset.range (k+1), (-x)^i / i.factorial

private lemma T_succ (k : ℕ) : T (k+1) =
    fun x => T k x + (-x)^(k+1) / (k+1).factorial := by
  ext x
  exact Finset.sum_range_succ _ _

private lemma T_deriv (k : ℕ) (x : ℝ) : HasDerivAt (T (k+1)) (-T k x) x := by
  induction k with
  | zero =>
    have he : T 1 = fun x => 1-x := by ext; simp [T,Finset.sum_range_succ]; ring
    rw [he,show T 0 x = 1 by simp [T]]
    exact ((hasDerivAt_id' x).const_sub 1)
  | succ k ih =>
    rw [T_succ (k+1)]
    refine (ih.fun_add ((((hasDerivAt_id' x).neg).pow (k+1+1)).div_const _)).congr_deriv ?_
    rw [T_succ k,Nat.factorial_succ (k+1)]
    simp only [Pi.neg_apply, Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    have hf : 0 < ((k+1).factorial:ℝ) := by positivity
    field_simp
    ring

private lemma T_zero (k : ℕ) : T k 0 = 1 := by
  induction k with
  | zero => simp [T]
  | succ k ih => simp [T_succ k,ih]

lemma T_bound (k : ℕ) (hx : 0 ≤ x) :
    0 ≤ (-1:ℝ)^k*(T k x - exp (-x)) := by
  induction k generalizing x with
  | zero => simpa [T] using exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  | succ k ih =>
    let g := fun z => (-1:ℝ)^(k+1)*(T (k+1) z - exp (-z))
    have hd (z : ℝ) : HasDerivAt g ((-1:ℝ)^k*(T k z - exp (-z))) z := by
      refine (((T_deriv k z).fun_sub (hasDerivAt_id' z).neg.exp).const_mul _).congr_deriv ?_
      simp only [Pi.neg_apply,pow_succ]
      ring
    have hm : MonotoneOn g (Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [(hd z).deriv]
      exact ih (interior_subset hz).1
    exact (show 0 = g 0 by simp [g,T_zero]).le.trans
      (hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx)

private def plus (x : ℝ) :=
  x-x^3/6+x^5/40-x^7/336+x^9/3456-x^11/42240+x^13/599040-x^15/9676800+x^17/175472640
private def minus (x : ℝ) := plus x - x^19/3530096640

private lemma plus_deriv (x : ℝ) : HasDerivAt plus (T 8 (x^2/2)) x := by
  have hi := hasDerivAt_id' x
  refine ((((((((hi.fun_sub ((hi.pow 3).div_const 6)).fun_add ((hi.pow 5).div_const 40)).fun_sub
    ((hi.pow 7).div_const 336)).fun_add ((hi.pow 9).div_const 3456)).fun_sub
    ((hi.pow 11).div_const 42240)).fun_add ((hi.pow 13).div_const 599040)).fun_sub
    ((hi.pow 15).div_const 9676800)).fun_add ((hi.pow 17).div_const 175472640)).congr_deriv ?_
  norm_num [T,Finset.sum_range_succ,Nat.factorial]
  ring

private lemma minus_deriv (x : ℝ) : HasDerivAt minus (T 9 (x^2/2)) x := by
  refine ((plus_deriv x).fun_sub (((hasDerivAt_id' x).pow 19).div_const _)).congr_deriv ?_
  rw [T_succ 8]
  norm_num [Nat.factorial]
  ring

private def g (x : ℝ) := exp (-(x^2/2))

private lemma normal_poly (hx : 0 ≤ x) :
    minus x ≤ (∫ y in 0..x, g y) ∧ (∫ y in 0..x, g y) ≤ plus x := by
  have hc : Continuous g := by unfold g; fun_prop
  have ht (k : ℕ) : Continuous (fun y : ℝ => T k (y^2/2)) := by
    unfold T
    fun_prop
  have hh (y : ℝ) : T 9 (y^2/2) ≤ g y ∧ g y ≤ T 8 (y^2/2) := by
    have hl := T_bound 9 (by positivity : 0 ≤ y^2/2)
    have hu := T_bound 8 (by positivity : 0 ≤ y^2/2)
    norm_num at hl hu
    unfold g
    constructor <;> linarith only [hl,hu]
  have hl := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    ((ht 9).intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun y _ => (hh y).1)
  have hu := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx
    (hc.intervalIntegrable _ _) ((ht 8).intervalIntegrable _ _) (fun y _ => (hh y).2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => minus_deriv y)
    ((ht 9).intervalIntegrable _ _),show minus 0 = 0 by norm_num [minus,plus],sub_zero] at hl
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => plus_deriv y)
    ((ht 8).intervalIntegrable _ _),show plus 0 = 0 by norm_num [plus],sub_zero] at hu
  exact ⟨hl,hu⟩

private lemma gauss_scale :
    0.39894228 ≤ 1/√(2*π) ∧ 1/√(2*π) ≤ 0.39894229 := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity)]
    linarith only [Real.pi_lt_d20]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,sq_sqrt (by positivity)]
  linarith only [Real.pi_gt_d20]

private lemma normBounds (hx : 0 ≤ x) :
    0.39894228*minus x ≤ 1/2-Q x ∧ 1/2-Q x ≤ 0.39894229*plus x := by
  have he : φ = fun y => 1/√(2*π)*g y := by
    ext y
    rw [φ,g,neg_div]
    ring
  rw [Q,sub_sub_cancel,he,intervalIntegral.integral_const_mul]
  have hp : 0 ≤ ∫ y in 0..x, g y :=
    intervalIntegral.integral_nonneg hx fun y _ => (exp_pos _).le
  obtain ⟨hl,hu⟩ := normal_poly hx
  exact ⟨(mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 0.39894228)).trans
    (mul_le_mul_of_nonneg_right gauss_scale.1 hp),
    (mul_le_mul_of_nonneg_right gauss_scale.2 hp).trans
      (mul_le_mul_of_nonneg_left hu (by norm_num))⟩

private lemma antitone_Q : Antitone Q := by
  have hc : Continuous φ := by unfold φ; fun_prop
  intro x y h
  unfold Q
  refine sub_le_sub_left ?_ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
    (hc.intervalIntegrable x y)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg h fun z _ => by unfold φ; positivity)

private lemma sub_bound {m n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (m:ℝ)-n ≤ x) :
    ((m-n:ℕ):ℝ) ≤ x := by
  rcases le_total n m with h'|h'
  · rwa [Nat.cast_sub h']
  simpa [Nat.sub_eq_zero_of_le h'] using hx

private lemma floor_bound {a b : ℕ} (hb : 0 < (b:ℝ)) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b := by
  rw [le_div_iff₀ hb]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma ceil_bound {a b : ℕ} (hb : 0 < (b:ℝ)) :
    (a:ℝ)/b ≤ ((a/b+1:ℕ):ℝ) := by
  rw [div_le_iff₀ hb]
  have h : 0 < b := by exact_mod_cast hb
  exact_mod_cast (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (a/b)) |>.le

private lemma Spos : 0 < (S:ℝ) := by norm_num [S]

private lemma step_bound (v k : ℕ) (hk : 0 < (k:ℝ)) :
    √((v:ℝ)/S) ≤ (step v k:ℝ)/S := by
  have hs := Spos
  have he := ceil_bound (a := k*k+v*S) (b := 2*k) (by push_cast; positivity)
  refine le_trans ?_ (div_le_div_of_nonneg_right he hs.le)
  push_cast
  rw [le_div_iff₀ hs,le_div_iff₀ (by positivity)]
  have hx : (√((v:ℝ)/S)*S)^2 = (v:ℝ)*S := by
    rw [mul_pow,sq_sqrt (by positivity)]
    field_simp
  nlinarith only [hx,sq_nonneg ((k:ℝ)-√((v:ℝ)/S)*S)]

private lemma top_bound (v : ℕ) : √((v:ℝ)/S) ≤ (top v:ℝ)/S := by
  apply step_bound
  unfold step
  push_cast
  positivity

private lemma bot_bound {v : ℕ} (hv : 0 < (v:ℝ)) :
    0 < (bot v:ℝ)/S ∧ (bot v:ℝ)/S ≤ √((v:ℝ)/S) := by
  have hs := Spos
  have ht := top_bound v
  have hh : 0 < (top v:ℝ) := by
    have := (sqrt_pos.mpr (div_pos hv hs)).trans_le ht
    rwa [lt_div_iff₀ hs,zero_mul] at this
  rw [bot,Nat.cast_max,Nat.cast_one]
  refine ⟨div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hs,?_⟩
  rw [div_le_iff₀ hs,max_le_iff]
  constructor
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity),one_pow]
    have hv' : 1 ≤ (v:ℝ) := by exact_mod_cast (show 1 ≤ v by exact_mod_cast hv)
    have hs' : 1 ≤ (S:ℝ) := by norm_num [S]
    field_simp
    exact one_le_mul_of_one_le_of_one_le hv' hs'
  refine le_trans (floor_bound hh) ?_
  rw [Nat.cast_mul,div_le_iff₀ hh]
  rw [le_div_iff₀ hs] at ht
  have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ √((v:ℝ)/S)*S by positivity)
  rw [← sq,mul_pow,sq_sqrt (by positivity)] at h
  convert h using 1
  field_simp

variable (hc : c.Valid)
include hc

lemma height_pos : 0 < (c.height:ℝ) := by
  exact_mod_cast (show 0 < c.height by rcases hc.size with h|h <;> omega)
lemma Gpos : 0 < (c.G:ℝ) := by exact_mod_cast hc.cells
lemma Npos : 0 < (c.N:ℝ) := by have := hc.dim; exact_mod_cast (show 0 < c.N by omega)
lemma Nlo : 200 ≤ (c.N:ℝ) := by exact_mod_cast hc.dim
lemma Ble : c.B ≤ 7 := by
  have hh : (c.b:ℝ) ≤ 255 := by exact_mod_cast hc.width
  unfold B
  nlinarith [Nat.cast_nonneg (α := ℝ) c.b]
lemma P_le : c.P ≤ 1 := (div_le_one (by norm_num)).mpr (by exact_mod_cast hc.prob)
lemma d_le : 0 ≤ 1-c.d₁/c.N := by
  rw [sub_nonneg,div_le_one (Npos hc),d₁,div_le_iff₀ (by norm_num),mul_comm]
  exact_mod_cast hc.clip
lemma z_mem (hj : j ≤ c.height) : c.z j ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold z; positivity,(div_le_one (height_pos hc)).mpr (by exact_mod_cast hj)⟩

private lemma pos_eq (i j : ℕ) : (c.posArg i j:ℝ)/S = 1+c.B*c.L i*c.z j := by
  have he := congrArg (fun a : ℕ => (a:ℝ)) hc.edge
  push_cast at he
  unfold posArg B L z
  push_cast
  have hs := Spos
  have hg := Gpos hc
  have hh := height_pos hc
  field_simp
  linear_combination i*j*(c.b:ℝ)^2*he

private lemma pos_lo (i j : ℕ) : 0 < (bot (c.posArg i j):ℝ)/S ∧
    (bot (c.posArg i j):ℝ)/S ≤ √(1+c.B*c.L i*c.z j) := by
  rw [← pos_eq hc]
  have := Spos
  exact bot_bound (by unfold posArg; push_cast; positivity)

private lemma pos_hi (i j : ℕ) : √(1+c.B*c.L i*c.z j) ≤ (top (c.posArg i j):ℝ)/S := by
  rw [← pos_eq hc]
  exact top_bound _

private lemma Ymem (hj : j < c.height) : c.B*c.z (j+1) ∈ Icc (0:ℝ) 7 := by
  have hh := z_mem hc (Nat.succ_le_iff.mpr hj)
  have hb : 0 ≤ c.B := sq_nonneg _
  exact ⟨mul_nonneg hb hh.1,(mul_le_of_le_one_right hb hh.2).trans (Ble hc)⟩

private lemma neg_lo (hj : j < c.height) : 0 < (bot (c.negArg j):ℝ)/S ∧
    (bot (c.negArg j):ℝ)/S ≤ √(1-c.B*c.z (j+1)/c.N) := by
  have hs := Spos
  have hn := Npos hc
  have hh := height_pos hc
  have he := congrArg (fun a : ℕ => (a:ℝ)) hc.rad
  push_cast at he
  have he' : (↑(c.b^2*c.rad*(j+1):ℕ):ℝ)/S = c.B*c.z (j+1)/c.N := by
    unfold B z
    push_cast
    field_simp
    linear_combination (c.b:ℝ)^2*he
  have hp : c.B*c.z (j+1)/c.N < 1 := (div_lt_one hn).mpr (by linarith [(Ymem hc hj).2,Nlo hc])
  have hv : c.b^2*c.rad*(j+1) < S := by
    rw [← he',div_lt_one hs] at hp
    exact_mod_cast hp
  have hx : (c.negArg j:ℝ)/S = 1-c.B*c.z (j+1)/c.N := by
    rw [negArg,Nat.cast_sub hv.le,sub_div,div_self hs.ne',he']
  rw [← hx]
  exact bot_bound (by exact_mod_cast (show 0 < c.negArg j from Nat.sub_pos_of_lt hv))

private lemma high_arg (i : ℕ) (hj : j < c.height) :
    U c.B (c.L i) (c.z j) / √(1-c.B*c.z (j+1)/c.N) ≤ (c.high i j:ℝ)/S := by
  have hs := Spos
  have hh := height_pos hc
  have hl := pos_lo hc i c.height
  rw [show c.z c.height = 1 from div_self hh.ne',mul_one] at hl
  have hm := pos_lo hc i j
  have hd := neg_lo hc hj
  have hbt := add_pos hl.1 hm.1
  have hbt' : 0 < (bot (c.posArg i c.height):ℝ)+bot (c.posArg i j) := by
    rwa [← add_div,lt_div_iff₀ hs,zero_mul] at hbt
  have hd' : 0 < (bot (c.negArg j):ℝ) := by
    have := hd.1
    rwa [lt_div_iff₀ hs,zero_mul] at this
  rw [high]
  refine le_trans ?_ (div_le_div_of_nonneg_right (ceil_bound (by push_cast; positivity)) hs.le)
  rw [U, B, sqrt_sq (by positivity)]
  have hp : 0 ≤ c.b/100*(1-c.z j) := mul_nonneg (by positivity) (sub_nonneg.mpr (z_mem hc hj.le).2)
  refine le_trans (div_le_div_of_nonneg_left (div_nonneg hp (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) hd.1 hd.2) ?_
  refine le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hp hbt (add_le_add hl.2 hm.2)) hd.1.le) ?_
  rw [← add_div]
  unfold z
  simp only [Nat.cast_mul,Nat.cast_sub hj.le,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  apply le_of_eq
  field_simp

private lemma low_arg (r : ℕ) (hj : j < c.height) : (c.low r j:ℝ)/S ≤ U c.B (c.R r) (c.z (j+1)) := by
  have hs := Spos
  have hh := height_pos hc
  have hl := pos_hi hc (r+1) c.height
  rw [show c.z c.height = 1 from div_self hh.ne',mul_one] at hl
  have hm := pos_hi hc (r+1) (j+1)
  have hp : 0 < √(1+c.B*c.L (r+1))+√(1+c.B*c.L (r+1)*c.z (j+1)) := by unfold B L z; positivity
  have hbt := hp.trans_le (add_le_add hl hm)
  have hbt' : 0 < (top (c.posArg (r+1) c.height):ℝ)+c.right r j := by
    rwa [← add_div,lt_div_iff₀ hs,zero_mul] at hbt
  rw [low,U,B,sqrt_sq (by positivity)]
  refine le_trans (div_le_div_of_nonneg_right (floor_bound (by push_cast; positivity)) hs.le) ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left (mul_nonneg (by positivity)
    (sub_nonneg.mpr (z_mem hc (Nat.succ_le_iff.mpr hj)).2)) hp (add_le_add hl hm))
  rw [← add_div]
  unfold z
  simp only [Nat.cast_mul,Nat.cast_sub (Nat.succ_le_iff.mpr hj),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add]
  unfold right at hbt' ⊢
  apply le_of_eq
  field_simp
  push_cast
  ring

private lemma left_bound (y : ℕ) :
    (c.leftC y:ℝ)/S ≤ max 0 ((1-c.P)*Q (y/S)) := by
  have hs := Spos
  have hm : 0 < (M:ℝ) := by unfold M; push_cast; positivity
  have hu := (normBounds (x := (y:ℝ)/S) (by positivity)).2
  have hp : 0 ≤ 100-(c.prob:ℝ) := sub_nonneg.mpr (by exact_mod_cast hc.prob)
  rw [leftC]
  refine (div_le_div_of_nonneg_right (floor_bound (by push_cast; positivity)) hs.le).trans ?_
  rw [Nat.cast_mul,div_right_comm,mul_div_cancel_right₀ _ hs.ne',Nat.cast_mul,Nat.cast_sub hc.prob]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  rcases le_total (42908324659200*S^19*50000000+39894229*mo y) (39894229*po y) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,mul_zero]; positivity
  rw [Nat.cast_sub h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  unfold po mo M P
  push_cast
  unfold plus at hu
  field_simp at hu ⊢
  linarith only [mul_le_mul_of_nonneg_left hu hp]

private lemma right_bound (y : ℕ) :
    (c.rightC y:ℝ)/S ≤ max 0 (c.P*(1-c.d₁/c.N)*(1/2-Q (y/S))) := by
  have hs := Spos
  have hn := Npos hc
  have hm : 0 < (M:ℝ) := by unfold M; push_cast; positivity
  have hl := (normBounds (x := (y:ℝ)/S) (by positivity)).1
  have hp : 0 ≤ (c.prob:ℝ)*(100*c.N-(c.d:ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hc.clip))
  rw [rightC]
  refine (div_le_div_of_nonneg_right (floor_bound (by push_cast; positivity)) hs.le).trans ?_
  rw [Nat.cast_mul,div_right_comm,mul_div_cancel_right₀ _ hs.ne',Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hc.clip]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  rcases le_total (po y) (mo y+12155*y^19) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,mul_zero]; positivity
  rw [Nat.cast_sub h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  unfold po mo M P d₁
  push_cast
  unfold minus plus at hl
  field_simp at hl ⊢
  linarith only [mul_le_mul_of_nonneg_left hl hp]

private lemma level_bound (l r : ℕ) (hj : j < c.height) :
    (c.level l r j:ℝ)/S ≤ lowerCorr (c.grid hc) c.P c.N c.d₁ c.B (c.L l) (c.R r) j := by
  have hs := Spos
  have h₁ := (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (min_le_left (c.leftC (c.high l j)) (c.rightC (c.low r j)))) hs.le).trans
      (left_bound hc (c.high l j))
  have h₂ := (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (min_le_right (c.leftC (c.high l j)) (c.rightC (c.low r j)))) hs.le).trans
      (right_bound hc (c.low r j))
  change (c.level l r j:ℝ)/S ≤ max 0 (corr c.P c.N c.d₁ c.B (c.L l) (c.R r) (c.z j) (c.z (j+1)))
  rw [corr,max_min_distrib_left]
  exact le_min (h₁.trans (max_le_max_left _ (mul_le_mul_of_nonneg_left
    (antitone_Q (high_arg hc l hj)) (sub_nonneg.mpr (P_le hc)))))
    (h₂.trans (max_le_max_left _ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (antitone_Q (low_arg hc r hj)) _) (mul_nonneg (by unfold P; positivity)
        (d_le hc)))))

omit hc in
private lemma env_floor (c : Band) (v : ℕ) :
    (c.env v:ℝ)/S ≤ envelope c.a (v/S) := by
  have hs := Spos
  have ha : (c.A:ℝ) = c.a*S := by norm_num [A,S,a]; ring
  have he : 2*v ≤ c.A ↔ 2*((v:ℝ)/S) ≤ c.a := by
    rw [← mul_div_assoc,div_le_iff₀ hs,← ha]
    exact_mod_cast Iff.rfl
  rw [envelope,env]
  by_cases h : 2*v ≤ c.A
  · rw [ite_eq_left h,ite_eq_left (he.mp h)]
  rw [ite_eq_right h,ite_eq_right (mt he.mpr h)]
  have hm := not_le.mp h
  have hv : 0 < (v:ℝ) := by exact_mod_cast (show 0 < v from by omega)
  have hq : c.A^2 ≤ 4*c.A*v := by nlinarith
  refine (div_le_div_of_nonneg_right (floor_bound (by push_cast; positivity)) hs.le).trans ?_
  rw [Nat.cast_sub hq]
  push_cast
  rw [ha]
  field_simp
  linarith

omit hc in
lemma env_le {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : x ≤ y) : envelope a x ≤ envelope a y := by
  have hg := gain_lower ha h hx le_rfl (right_mem_Icc.mpr zero_le_one) (one_mul (1:ℝ)).le
  have he : envelope a y = gain a y 1 := by
    unfold envelope gain SignedPair.saving
    simp only [one_pow,mul_one]
    split <;> ring
  rw [he]
  simpa only [one_pow,one_mul] using hg

private lemma env_bound (l r : ℕ) (hj : j < c.height) :
    (c.env (c.level l r j):ℝ)/S ≤ envelope c.a
      (lowerCorr (c.grid hc) c.P c.N c.d₁ c.B (c.L l) (c.R r) j) := by
  exact (env_floor _ _).trans (env_le (by unfold a; positivity) (by positivity) (level_bound hc l r hj))

private lemma Hpos : 0 < (c.H:ℝ) := by
  have := height_pos hc
  unfold H
  push_cast
  positivity

private lemma Fpos : 0 < (c.F:ℝ) := by
  have := Hpos hc
  unfold F
  push_cast
  positivity

set_option maxHeartbeats 1000000 in
private lemma exp_floor (x : ℕ) :
    ((c.ep x-c.em x:ℕ):ℝ)/c.F ≤ exp (-((x:ℝ)/c.H)) := by
  have hf := Fpos hc
  have hh := Hpos hc
  have he := T_bound 17 (by positivity : 0 ≤ (x:ℝ)/c.H)
  have ht : ((c.ep x:ℝ)-c.em x)/c.F = T 17 ((x:ℝ)/c.H) := by
    unfold ep em F
    push_cast
    norm_num [T,Finset.sum_range_succ,Nat.factorial]
    field_simp
    ring
  rw [div_le_iff₀ hf]
  refine sub_bound (by positivity) ?_
  rw [← div_le_iff₀ hf,ht]
  norm_num at he
  linarith only [he]

private lemma weight_factor {v : ℕ} (hv : (v:ℝ)/S = y) (hy : y ∈ Icc (0:ℝ) 7) :
    0 < (c.wd v:ℝ) ∧ (c.wg v:ℝ)/c.wd v ≤ 1-slack c.N y := by
  have hs := Spos
  have hn := Npos hc
  have hn' := Nlo hc
  have hy₁ := hy.2
  have hδ : 0 < 1-y/c.N := sub_pos.mpr ((div_lt_one hn).mpr (by linarith))
  have hp : 0 < c.N*S-(v:ℝ) := by rw [sub_pos,← div_lt_iff₀ hs,hv]; linarith
  have hp' : v ≤ c.N*S := by exact_mod_cast (sub_pos.mp hp).le
  have hd : 0 < (c.wd v:ℝ) := by
    rw [wd,Nat.cast_mul,Nat.cast_sub hp']
    push_cast
    positivity
  refine ⟨hd,?_⟩
  have hq := power_positive hn' hy
  rw [lowerPower] at hq
  have he : 0 ≤ 1-slack c.N y := nonneg_of_mul_nonneg_right hq (exp_pos _)
  rw [div_le_iff₀ hd]
  refine sub_bound (mul_nonneg he hd.le) (le_of_eq ?_)
  rw [wd,Nat.cast_mul,Nat.cast_sub hp']
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub (show 1 ≤ c.N by have := hc.dim; omega),
    Nat.cast_one,Nat.cast_ofNat]
  unfold slack
  have hδ' : 0 < (c.N:ℝ)-y := by linarith
  field_simp
  rw [div_eq_iff hs.ne'] at hv
  rw [hv]
  ring

private lemma vfactor (hj : j < c.height) :
    0 < (c.wd (c.b^2*(j+1)*c.scale):ℝ) ∧
      (c.wg (c.b^2*(j+1)*c.scale):ℝ)/c.wd (c.b^2*(j+1)*c.scale) ≤ 1-slack c.N (c.B*c.z (j+1)) := by
  refine weight_factor hc ?_ (Ymem hc hj)
  have hh := height_pos hc
  have hs := Spos
  have he := congrArg (fun a : ℕ => (a:ℝ)) hc.strip
  push_cast at he
  unfold B z
  push_cast
  field_simp
  linear_combination (c.b:ℝ)^2*he

private lemma E_bound (hj : j < c.height) :
    ((c.ep (c.b^2*(j+1))-c.em (c.b^2*(j+1)):ℕ):ℝ)/c.F *
      ((c.wg (c.b^2*(j+1)*c.scale):ℝ)/c.wd (c.b^2*(j+1)*c.scale)) ≤ lowerPower c.N (c.B*c.z (j+1)) := by
  rw [lowerPower]
  have he := exp_floor hc (c.b^2*(j+1))
  rw [show -(((c.b^2*(j+1):ℕ):ℝ)/c.H) = -(c.B*c.z (j+1))/2 by
    unfold H B z; push_cast; ring] at he
  exact mul_le_mul he (vfactor hc hj).2 (by positivity) (exp_pos _).le

def sum (hc : c.Valid) (i : ℕ) :=
  uniformSum (c.grid hc) c.a c.P c.N c.d₁ c.B (c.L i) (c.R i)

omit hc in
lemma L_mono (c : Band) : Monotone c.L := by
  intro x y h
  unfold L
  gcongr

omit hc in
lemma R_mono (c : Band) : Monotone c.R :=
  fun _ _ h => c.L_mono (Nat.succ_le_succ h)

private lemma U_anti (hj : j ≤ c.height) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    U c.B y (c.z j) ≤ U c.B x (c.z j) := by
  have hz := (z_mem hc hj).1
  have hm := sub_nonneg.mpr (z_mem hc hj).2
  have hb : 0 ≤ c.B := sq_nonneg _
  unfold U
  gcongr

private lemma env_wide (hli : l ≤ i) (hir : i ≤ r) (hj : j < c.height) :
    (c.env (c.level l r j):ℝ)/S ≤ envelope c.a
      (lowerCorr (c.grid hc) c.P c.N c.d₁ c.B (c.L i) (c.R i) j) := by
  refine (env_bound hc l r hj).trans (env_le (by unfold a; positivity) (le_max_left _ _) ?_)
  unfold lowerCorr corr
  refine max_le_max le_rfl (min_le_min (mul_le_mul_of_nonneg_left (antitone_Q ?_)
    (sub_nonneg.mpr (P_le hc))) (mul_le_mul_of_nonneg_left (sub_le_sub_left (antitone_Q ?_) _)
      (mul_nonneg (by unfold P; positivity) (d_le hc))))
  · exact div_le_div_of_nonneg_right
      (U_anti hc hj.le (by unfold L; positivity) (c.L_mono hli)) (sqrt_nonneg _)
  exact U_anti hc (Nat.succ_le_iff.mpr hj) (by unfold R L; positivity) (c.R_mono hir)

private lemma term_bound (hli : l ≤ i) (hir : i ≤ r) (hj : j < c.height) :
    (c.term l r j:ℝ)/(c.height*(S:ℝ)) ≤
      (c.z (j+1)-c.z j)*lowerPower c.N (c.B*c.z (j+1)) *
      envelope c.a (lowerCorr (c.grid hc) c.P c.N c.d₁ c.B (c.L i) (c.R i) j) /
      √(1+c.B*c.R i*c.z (j+1)) := by
  have hroot : 0 < √(1+c.B*c.R i*c.z (j+1)) := by unfold R L B z; positivity
  have ht : √(1+c.B*c.R i*c.z (j+1)) ≤ (c.right r j:ℝ)/S := by
    refine le_trans ?_ (pos_hi hc (r+1) (j+1))
    have hc₀ : 0 ≤ c.B := sq_nonneg _
    have hz := (z_mem hc (Nat.succ_le_iff.mpr hj)).1
    have he : c.R i ≤ c.L (r+1) := c.R_mono hir
    gcongr
  have hhp := hroot.trans_le ht
  have hs := Spos
  have hH := height_pos hc
  have hh : 0 < (c.right r j:ℝ) := by rw [lt_div_iff₀ hs,zero_mul] at hhp; exact hhp
  have hw := (vfactor hc hj).1
  have hf := Fpos hc
  have hE := E_bound hc hj
  have hC := env_wide hc hli hir hj
  have he := power_positive (Nlo hc) (Ymem hc hj)
  have hZ : c.z (j+1)-c.z j = 1/(c.height:ℝ) := by unfold z; push_cast; ring
  rw [hZ]
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1/(c.height:ℝ))) hC
    (by positivity) (by positivity)) hroot.le)
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hroot ht)
  unfold term
  dsimp only
  refine le_trans (div_le_div_of_nonneg_right
    (floor_bound (by push_cast; positivity)) (by positivity)) (le_of_eq ?_)
  push_cast
  rw [div_div_eq_mul_div]
  ring

omit hc in
private lemma block_eq (c : Band) (l r k j : ℕ) :
    c.block l r k j = ∑ m ∈ Finset.range (2^k), c.term l r (j+m) := by
  induction k generalizing j with
  | zero => simp [block]
  | succ k ih =>
    rw [block,ih,ih,pow_succ,mul_two,Finset.sum_range_add]
    simp only [add_assoc]

private lemma total_eq (l r : ℕ) :
    c.total l r = ∑ m ∈ Finset.range c.height, c.term l r m := by
  rw [total]
  rcases hc.size with h|h
  · rw [ite_eq_left h,block_eq,h]
    simp only [zero_add]
    rfl
  rw [ite_eq_right (by omega),block_eq,block_eq,h,show 1280 = 2^10+2^8 by decide,
    Finset.sum_range_add]
  simp only [zero_add]
  rfl

theorem lower (hli : l ≤ i) (hir : i ≤ r) :
    (c.total l r:ℝ)/(c.height*(S:ℝ)) ≤ sum hc i := by
  rw [total_eq hc]
  simp only [Nat.cast_sum,Finset.sum_div]
  unfold sum uniformSum lowerSum
  apply Finset.sum_le_sum
  intro j hj
  exact term_bound hc hli hir (Finset.mem_range.mp hj)

theorem certified (hli : l ≤ i) (hir : i ≤ r) {v : ℕ}
    (h : v*(c.height*S) ≤ 1000000000000*c.total l r) :
    (v:ℝ)/1000000000000 ≤ sum hc i := by
  have hs := Spos
  have hh := height_pos hc
  refine le_trans ?_ (lower hc hli hir)
  rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (1000000000000:ℝ)]
  exact_mod_cast h

end Band
end SphericalCovering.SignedGaussianKernel
