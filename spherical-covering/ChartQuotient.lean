module

public import ChartSeries
public import ChartTaylor

@[expose] public section

/-! # Shared-chart polynomial quotient certificates

Polynomial centers are combined before evaluating a cell. Constant radii
control perturbations on the full unit interval. A leaf translates and
rescales the *combined* polynomials, and tests the denominator and the
residual after subtracting the proposed central quotient. -/
noncomputable section
namespace SphericalCovering.ChartQuotient
open Polynomial Finset Real Set ChartGaussian.TestData ChartConcentration ChartIdent
open ChartGaussian.Moments.Mass.Taylor

variable {n N : ℕ} {c v z x y k w τ : ℝ}

def weight (P : ℝ[X]) := ∑ i ∈ P.support, |P.coeff i|

lemma weight_le (P : ℝ[X]) (hz : |z| ≤ 1) : |P.eval z| ≤ weight P := by
  rw [eval_eq_sum,Polynomial.sum_def]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

structure Ball where
  poly : ℝ[X]
  err : ℝ

namespace Ball

def Has (A : Ball) (z x : ℝ) := |x-A.poly.eval z| ≤ A.err

def exactPoly (P : ℝ[X]) : Ball := ⟨P,0⟩
def scalar (a : ℝ) := exactPoly (C a)
def affine (a b : ℝ) := exactPoly (C a+C b*X)
def add (A B : Ball) : Ball := ⟨A.poly+B.poly,A.err+B.err⟩
def sub (A B : Ball) : Ball := ⟨A.poly-B.poly,A.err+B.err⟩
def mul (A B : Ball) : Ball := ⟨A.poly*B.poly,
  A.err*weight B.poly+weight A.poly*B.err+A.err*B.err⟩

variable {A B : Ball}

theorem scalar_has (z a : ℝ) : (scalar a).Has z a := by simp [Has,scalar,exactPoly]

theorem affine_has (z a b : ℝ) : (affine a b).Has z (a+b*z) := by simp [Has,affine,exactPoly]

theorem Has.add (ha : A.Has z x) (hb : B.Has z y) : (A.add B).Has z (x+y) := by
  unfold Has at *
  simp only [Ball.add,eval_add]
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

theorem Has.sub (ha : A.Has z x) (hb : B.Has z y) : (A.sub B).Has z (x-y) := by
  unfold Has at *
  simp only [Ball.sub,eval_sub]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem Has.mul (ha : A.Has z x) (hb : B.Has z y) (hz : |z| ≤ 1) : (A.mul B).Has z (x*y) := by
  unfold Has at *
  simp only [Ball.mul,eval_mul]
  rw [show x*y-A.poly.eval z*B.poly.eval z = (x-A.poly.eval z)*B.poly.eval z+
      A.poly.eval z*(y-B.poly.eval z)+(x-A.poly.eval z)*(y-B.poly.eval z) by ring]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul ha (weight_le _ hz) (abs_nonneg _) ((abs_nonneg _).trans ha)
  · rw [abs_mul]
    exact mul_le_mul (weight_le _ hz) hb (abs_nonneg _) ((abs_nonneg _).trans (weight_le _ hz))
  · rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Coefficients on `z = m + r*t`, `|t| ≤ 1`. -/
def localPoly (A : Ball) (m r : ℝ) := A.poly.comp (C m+C r*X)

def lower (A : Ball) (m r : ℝ) :=
  let Q := A.localPoly m r
  Q.coeff 0-weight (Q-C (Q.coeff 0))-A.err

def upperAbs (A : Ball) (m r : ℝ) := weight (A.localPoly m r)+A.err

lemma Has.bounds (ha : A.Has z x) {m r t : ℝ} (ht : |t| ≤ 1) (he : z = m+r*t) :
    A.lower m r ≤ x ∧ |x| ≤ A.upperAbs m r := by
  let Q := A.localPoly m r
  have hQ : Q.eval t = A.poly.eval z := by simp [Q,localPoly,he]
  have h₁ := weight_le (Q-C (Q.coeff 0)) ht
  have h₂ := weight_le Q ht
  rw [eval_sub,eval_C,hQ] at h₁
  rw [hQ] at h₂
  unfold Has at ha
  refine ⟨?_,?_⟩
  · change Q.coeff 0-weight (Q-C (Q.coeff 0))-A.err ≤ x
    linarith only [(abs_le.mp h₁).1,(abs_le.mp ha).1]
  · change |x| ≤ weight Q + A.err
    rw [show x = A.poly.eval z+(x-A.poly.eval z) by ring]
    exact (abs_add_le _ _).trans (add_le_add h₂ ha)

/-- Keep the error of the denominator as an absolute ball even when the
nominal residual has zero constant coefficient. -/
def residual (A B : Ball) (q : ℝ) : Ball :=
  ⟨A.poly-C q*B.poly,A.err+|q| * B.err⟩

theorem Has.residual (ha : A.Has z x) (hb : B.Has z y) (q : ℝ) :
    (A.residual B q).Has z (x-q*y) := by
  unfold Has at *
  simp only [Ball.residual,eval_sub,eval_mul,eval_C]
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans (add_le_add ha ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

end Ball

structure Ratio where
  num : Ball
  den : Ball

namespace Ratio

def Has (R : Ratio) (z x : ℝ) :=
  ∃ a b, R.num.Has z a ∧ R.den.Has z b ∧ x = a/b

/-- `q` is arbitrary; the constant-coefficient quotient is one choice. -/
def proposal (R : Ratio) := R.num.poly.coeff 0/R.den.poly.coeff 0

structure Leaf (R : Ratio) (I : Enclosure) (a b q : ℝ) : Prop where
  positive : 0 < R.den.lower ((a+b)/2) ((b-a)/2)
  error : (R.num.residual R.den q).upperAbs ((a+b)/2) ((b-a)/2) ≤
    min (q-I.lo) (I.hi-q)*R.den.lower ((a+b)/2) ((b-a)/2)

/-- A common hull over a finite subdivision, including the uniform dyadic
subdivisions of depths zero through four. -/
inductive Checks (R : Ratio) (I : Enclosure) : ℝ → ℝ → Prop where
  | leaf {a b q : ℝ} : R.Leaf I a b q → R.Checks I a b
  | split {a b t : ℝ} : t ∈ Icc a b → R.Checks I a t → R.Checks I t b → R.Checks I a b

variable {R : Ratio} {I : Enclosure} {a b q : ℝ}

private lemma rescale (hz : z ∈ Icc a b) : ∃ t : ℝ, |t| ≤ 1 ∧ z = (a+b)/2+(b-a)/2*t := by
  rcases (hz.1.trans hz.2).eq_or_lt with h|h
  · exact ⟨0,by norm_num,by linarith [hz.1,hz.2]⟩
  have hp : 0 < (b-a)/2 := by linarith
  refine ⟨(z-(a+b)/2)/((b-a)/2),abs_le.mpr ⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩,?_⟩
  · linarith [hz.1]
  · linarith [hz.2]
  · rw [mul_div_cancel₀ _ hp.ne']; ring

theorem Leaf.sound (h : R.Leaf I a b q) (hz : z ∈ Icc a b)
    (hx : R.num.Has z x) (hy : R.den.Has z y) : 0 < y ∧ I.Contains (x/y) := by
  obtain ⟨t,ht,he⟩ := rescale hz
  have hl := (hy.bounds ht he).1
  have hp := h.positive.trans_le hl
  have hu := ((hx.residual hy q).bounds ht he).2.trans h.error
  have hq := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hu) h.positive
  have hm := hu.trans (mul_le_mul_of_nonneg_left hl hq)
  rw [show x/y = q+(x-q*y)/y by field_simp; ring]
  have hh : |(x-q*y)/y| ≤ min (q-I.lo) (I.hi-q) := by
    rw [abs_div,abs_of_pos hp]; exact (div_le_iff₀ hp).mpr hm
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  exact ⟨hp,by unfold Enclosure.Contains; constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]⟩

theorem Checks.sound (h : R.Checks I a b) (hz : z ∈ Icc a b)
    (hx : R.num.Has z x) (hy : R.den.Has z y) : 0 < y ∧ I.Contains (x/y) := by
  induction h with
  | leaf h => exact h.sound hz hx hy
  | @split a b t ht _ _ hl hr =>
    rcases le_total z t with h|h
    · exact hl ⟨hz.1,h⟩
    · exact hr ⟨h,hz.2⟩

theorem Checks.mem (h : R.Checks I (-1) 1) (hz : |z| ≤ 1) (hx : R.Has z x) : I.Contains x := by
  obtain ⟨_,_,ha,hb,rfl⟩ := hx
  exact (h.sound (abs_le.mp hz) ha hb).2

end Ratio

/-! ## Uniform Taylor balls for the regular price

The two normalized mass rows are proportional to `p₀` and `n p₀+r₁ p₁`
with the same factor. Cancelling it before forming the numerator avoids a
separate approximation to either balancing power. -/

def mid (I : Enclosure) := (I.lo+I.hi)/2

def spread (I : Enclosure) := |I.hi-I.lo|/2

def rowBall (d : Data) (J : ℕ) (τ : ℝ) : Ball :=
  ⟨∑ i ∈ range (J+1), C (mid (d.x i)*τ^i)*X^i,
    (∑ i ∈ range (J+1), spread (d.x i)*|τ| ^ i)+tail d.M J τ⟩

private lemma lower_mid (I : Enclosure) {s r : ℝ} (h : |s| ≤ r) :
    mid I*s-spread I*r ≤ I.lower s := by
  have h₁ : |mid I-I.lo| = spread I := by
    rw [mid,show (I.lo+I.hi)/2-I.lo = (I.hi-I.lo)/2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rfl
  have h₂ : |mid I-I.hi| = spread I := by
    rw [mid,show (I.lo+I.hi)/2-I.hi = -((I.hi-I.lo)/2) by ring,abs_neg,abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    rfl
  have aux {a : ℝ} (ha : |mid I-a| = spread I) : mid I*s-spread I*r ≤ a*s := by
    have he := mul_le_mul_of_nonneg_left h (abs_nonneg (mid I-a))
    rw [← abs_mul,ha] at he
    linarith only [(abs_le.mp he).2]
  unfold Enclosure.lower
  split
  · exact aux h₁
  · exact aux h₂

private lemma tail_mono {M : ℝ} (hM : 0 ≤ M) (J : ℕ) (hτ : |τ| < 1) (hz : |z| ≤ 1) :
    tail M J (τ*z) ≤ tail M J τ := by
  have he : |τ*z| ≤ |τ| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  unfold tail
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) he _) hM)
    (sub_pos.mpr hτ) (sub_le_sub_left he _)

theorem rowBall_has {d : Data} {J : ℕ} (hM : 0 ≤ d.M) (hτ : |τ| < 1) (hz : |z| ≤ 1)
    (hx : (d.eval J (τ*z)).Contains x) : (rowBall d J τ).Has z x := by
  have ht := tail_mono hM J hτ hz
  have he (i : ℕ) : |(τ*z)^i| ≤ |τ| ^ i := by
    rw [abs_pow,abs_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) hz) _
  have hl := sum_le_sum (s := range (J+1)) fun i _ => lower_mid (d.x i) (he i)
  have hr := sum_le_sum (s := range (J+1)) fun i _ =>
    lower_mid (d.x i) (show |-(τ*z)^i| ≤ |τ| ^ i by rw [abs_neg]; exact he i)
  simp only [sum_sub_distrib,mul_neg,sum_neg_distrib,mul_pow,← mul_assoc] at hl hr
  simp only [Data.eval,Enclosure.Contains,mul_pow] at hx
  simp only [Ball.Has,rowBall,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact abs_le.mpr ⟨by linarith only [hx.1,hl,ht],by linarith only [hx.2,hr,ht]⟩

structure Price (n : ℕ) where
  panel : Panel
  scale : ℝ

namespace Price

def row (p : Price n) (j : Bool) := rowBall (p.panel.d j n) p.panel.J p.scale

structure Ready (p : Price n) (N : ℕ) (k w : ℝ) : Prop where
  chain : Chain N p.panel
  active : Active N n
  center : p.panel.c = (k-1)/(n-1:ℝ)
  width : p.panel.r*p.scale = w/(n-1:ℝ)
  small : |p.scale| < 1
  major : ∀ j, 0 ≤ (p.panel.d j n).M
  left : 0 < k-|w|
  right : k+|w| < n

open ChartGaussian.Moments.Mass in
theorem Ready.realize {p : Price n} (hp : p.Ready N k w) (hn : 1 < n) (hz : |z| ≤ 1) :
    0 < k+w*z ∧ ∃ P p₀ : ℝ, 0 < p₀ ∧ (p.row true).Has z P ∧ (p.row false).Has z p₀ ∧
      regularPrice n (k+w*z) = P/p₀ := by
  have hw : |w*z| ≤ |w| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hz
  have hK : 0 < k+w*z := by linarith only [hp.left,(abs_le.mp hw).1]
  have hKn : k+w*z < n := by linarith only [hp.right,(abs_le.mp hw).2]
  have ht : |p.scale*z| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt hp.small
  let a := (k+w*z-1)/(n-1:ℝ)
  have he : p.panel.c+p.panel.r*(p.scale*z) = a := by
    rw [← mul_assoc,hp.width,hp.center]
    unfold a; ring
  have hvalid := hp.chain.valid hp.active ht
  rw [he] at hvalid
  have h₁ := hvalid.1
  have hf : 0 < factor n a := by unfold factor; positivity
  have hm : 0 < rawMass n false a := density_mass_pos (regular_integrable hn hK hKn)
  have hx (j : Bool) : (p.row j).Has z (ChartGaussian.Moments.Mass.X n j a) := by
    have h := hp.chain.sound hp.active ht j
    rw [he] at h
    exact rowBall_has (hp.major j) hp.small hz h
  refine ⟨hK,_,_,?_,hx true,hx false,?_⟩
  · simpa [ChartGaussian.Moments.Mass.X,link] using mul_pos hf hm
  · change (n:ℝ)+rawMass n true a/rawMass n false a = _
    simp only [ChartGaussian.Moments.Mass.X,link,ite_true,Bool.false_eq_true,ite_false,add_zero]
    field_simp
    ring

end Price

/-! ## Normalized affine input polynomials -/

open ChartSeries

def A (m : ℕ) (c v : ℝ) : Ball :=
  ⟨numerator m c v 0,|exitH m c| * radius ((m:ℝ)/2) (u₁ c v)⟩

def B (m : ℕ) (c v : ℝ) : Ball :=
  ⟨denominator m c v 0,|scale m c v| * radius ((m:ℝ)/2-1) (u₁ c v)⟩

lemma A_has {m : ℕ} {ε : ℝ} (hε : |ε| ≤ radius ((m:ℝ)/2) (u₁ c v)) (z : ℝ) :
    (A m c v).Has z ((numerator m c v ε).eval z) := by
  simp only [Ball.Has,A,numerator_eval,add_zero,← mul_sub,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_left hε (abs_nonneg _)

lemma B_has {m : ℕ} {ε : ℝ} (hε : |ε| ≤ radius ((m:ℝ)/2-1) (u₁ c v)) (hz : |z| ≤ 1) :
    (B m c v).Has z ((denominator m c v ε).eval z) := by
  simp only [Ball.Has,B,denominator_eval,mul_zero,add_zero,sub_sub_sub_cancel_left,← mul_sub,
    sub_add_cancel_left,abs_mul,abs_neg]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hz).trans hε) (abs_nonneg _)

structure Input (n : ℕ) where
  c : ℝ
  v : ℝ
  k : ℝ
  w : ℝ
  price : Price n

namespace Input

variable (d : Input n)

def ref := Ball.affine d.c d.v
def K := Ball.affine d.k d.w
def a := A (n-1) d.c d.v
def b := B (n-1) d.c d.v
def F := A n d.c d.v
def G := B n d.c d.v
def E₀ := d.F.sub (((Ball.scalar ((n-1:ℝ)/n)).mul d.ref).mul d.G)
def D₀ := ((Ball.scalar (1/(n:ℝ))).mul d.G).sub (d.ref.mul d.E₀)

def h : Ratio := ⟨d.a,d.b⟩
def H : Ratio := ⟨d.F,d.G⟩
def ell : Ratio := ⟨d.a.mul d.E₀,d.b.mul d.F⟩
def gap : Ratio := ⟨d.a.sub (d.ref.mul d.b),d.b⟩
def mult : Ratio := ⟨d.F.mul d.b,d.a.mul d.D₀⟩
def line : Ratio :=
  ⟨d.F.mul (d.a.sub (d.ref.mul d.b)),
    (d.G.mul ((Ball.scalar 1).sub (d.ref.mul d.ref))).mul d.a⟩
def k₁ : Ratio :=
  let den := (d.b.mul d.G).mul ((Ball.scalar 1).sub (d.ref.mul d.ref))
  ⟨(den.mul (Ball.scalar (1/(n:ℝ)))).sub (d.F.mul (d.a.sub (d.ref.mul d.b))),den⟩
def k₂ : Ratio :=
  let den := d.b.mul d.G
  ⟨(den.mul (Ball.scalar (1/(n:ℝ)))).sub (d.a.mul d.E₀),den⟩
def psi : Ratio := ⟨Ball.scalar 1,(Ball.scalar (T n d.c)).mul d.b⟩

/-- The two large terms are subtracted at the polynomial level, not after
enclosing their ranges. The first Taylor row is `p₀` up to common scaling. -/
def delta : Ratio :=
  let P := d.price.row true
  let p₀ := d.price.row false
  let np := (Ball.scalar n).mul p₀
  let diff := ((P.mul (Ball.scalar (T n d.c))).mul d.b).sub np
  ⟨(((diff.mul d.K).mul d.D₀).mul d.b).add ((np.mul d.a).mul (d.F.sub (d.K.mul d.E₀))),
    ((p₀.mul d.K).mul d.D₀).mul d.b⟩

structure Ready (d : Input n) (N : ℕ) : Prop where
  cap : ChartSeries.Test n d.c d.v
  price : d.price.Ready N d.k d.w

/-- Actual normalized concentration budget before choosing a curvature. -/
def budget (n : ℕ) (x K : ℝ) :=
  regularPrice n K/exitPsi n x-n+n*multiplier n x*exitH (n-1) x*
    (exitH (n-1) x/K-exitEll n x)

structure Actual (d : Input n) (z : ℝ) : Prop where
  h : d.h.Has z (exitH (n-1) (d.c+d.v*z))
  H : d.H.Has z (exitH n (d.c+d.v*z))
  ell : d.ell.Has z (exitEll n (d.c+d.v*z))
  gap : d.gap.Has z (exitH (n-1) (d.c+d.v*z)-(d.c+d.v*z))
  mult : d.mult.Has z (multiplier n (d.c+d.v*z))
  line : d.line.Has z (exitL n (d.c+d.v*z))
  k₁ : d.k₁.Has z (kappaOne n (d.c+d.v*z))
  k₂ : d.k₂.Has z (kappaTwo n (d.c+d.v*z))
  psi : d.psi.Has z (exitPsi n (d.c+d.v*z))
  delta : d.delta.Has z (budget n (d.c+d.v*z) (d.k+d.w*z))

variable {d}

private theorem actual_of_values {a b F G : ℝ} (hd : d.Ready N) (hz : |z| ≤ 1)
    (hv : Values n d.c (d.c+d.v*z) a b F G) (ha : d.a.Has z a) (hb : d.b.Has z b)
    (hF : d.F.Has z F) (hG : d.G.Has z G) : d.Actual z := by
  have hn := hd.cap.dim
  have hx := Ball.affine_has z d.c d.v
  have hk := Ball.affine_has z d.k d.w
  have hE : d.E₀.Has z (E n (d.c+d.v*z) F G) :=
    hF.sub (((Ball.scalar_has _ _).mul hx hz).mul hG hz)
  have hD : d.D₀.Has z (D n (d.c+d.v*z) F G) := by
    rw [ChartSeries.D,show G/(n:ℝ) = 1/(n:ℝ)*G by ring]
    exact ((Ball.scalar_has _ _).mul hG hz).sub (hx.mul hE hz)
  have hg := ha.sub (hx.mul hb hz)
  have hden := (hb.mul hG hz).mul ((Ball.scalar_has z 1).sub (hx.mul hx hz)) hz
  have hγ := Ball.scalar_has z (1/(n:ℝ))
  refine ⟨⟨_,_,ha,hb,hv.lower.mean⟩,⟨_,_,hF,hG,hv.upper.mean⟩,
    ⟨_,_,ha.mul hE hz,hb.mul hF hz,?_⟩,⟨_,_,hg,hb,hv.gap_eq⟩,
    ⟨_,_,hF.mul hb hz,ha.mul hD hz,?_⟩,
    ⟨_,_,hF.mul hg hz,(hG.mul ((Ball.scalar_has _ _).sub (hx.mul hx hz)) hz).mul ha hz,?_⟩,
    ⟨_,_,(hden.mul hγ hz).sub (hF.mul hg hz),hden,?_⟩,
    ⟨_,_,((hb.mul hG hz).mul hγ hz).sub (ha.mul hE hz),hb.mul hG hz,?_⟩,
    ⟨_,_,Ball.scalar_has _ _,(Ball.scalar_has _ _).mul hb hz,hv.price⟩,?_⟩
  · rw [hv.ell,div_mul_eq_mul_div,div_div]
  · have hp := hv.lower.Bpos
    rw [hv.mult]
    have h₁ := hv.lower.Apos
    have h₂ := hv.Dpos
    field_simp
  · rw [hv.line,sq]
  · have hb' := hv.lower.Bpos
    have hg' := hv.upper.Bpos
    have h₁ := hv.inner.1
    have h₂ := hv.inner.2
    have hr : 0 < 1-(d.c+d.v*z)^2 := by nlinarith
    rw [kappaOne,excess,hv.gap_eq,hv.upper.mean,← sq]
    field_simp
  · have hb' := hv.lower.Bpos
    have hg' := hv.upper.Bpos
    have hf' := hv.upper.Apos
    rw [kappaTwo,hv.upper.mean,hv.ell]
    field_simp
  obtain ⟨hK,P,p₀,hp,hP,hp₀,he⟩ := hd.price.realize (by omega) hz
  have hnp := (Ball.scalar_has z (n:ℝ)).mul hp₀ hz
  have hdif := ((hP.mul (Ball.scalar_has z (T n d.c)) hz).mul hb hz).sub hnp
  refine ⟨_,_,(((hdif.mul hk hz).mul hD hz).mul hb hz).add
    ((hnp.mul ha hz).mul (hF.sub (hk.mul hE hz)) hz),((hp₀.mul hk hz).mul hD hz).mul hb hz,?_⟩
  rw [budget,he]
  exact hv.budget hK hp

theorem Ready.actual (hd : d.Ready N) (hz : |z| ≤ 1) : d.Actual z := by
  obtain ⟨ε,δ,η,θ,hε,hδ,hη,hθ,hv⟩ := hd.cap.realize hz
  exact actual_of_values hd hz hv (A_has hε z) (B_has hδ hz) (A_has hη z) (B_has hθ hz)

structure Hull where
  h : Enclosure
  H : Enclosure
  ell : Enclosure
  gap : Enclosure
  mult : Enclosure
  line : Enclosure
  k₁ : Enclosure
  k₂ : Enclosure
  psi : Enclosure
  delta : Enclosure

structure Quotients (d : Input n) (I : Hull) : Prop where
  h : d.h.Checks I.h (-1) 1
  H : d.H.Checks I.H (-1) 1
  ell : d.ell.Checks I.ell (-1) 1
  gap : d.gap.Checks I.gap (-1) 1
  mult : d.mult.Checks I.mult (-1) 1
  line : d.line.Checks I.line (-1) 1
  k₁ : d.k₁.Checks I.k₁ (-1) 1
  k₂ : d.k₂.Checks I.k₂ (-1) 1
  psi : d.psi.Checks I.psi (-1) 1
  delta : d.delta.Checks I.delta (-1) 1

structure Check (d : Input n) (N : ℕ) (I : Hull) : Prop extends d.Ready N, d.Quotients I

structure Hull.Contains (I : Hull) (n : ℕ) (x K : ℝ) : Prop where
  h : I.h.Contains (exitH (n-1) x)
  H : I.H.Contains (exitH n x)
  ell : I.ell.Contains (exitEll n x)
  gap : I.gap.Contains (exitH (n-1) x-x)
  mult : I.mult.Contains (multiplier n x)
  line : I.line.Contains (exitL n x)
  k₁ : I.k₁.Contains (kappaOne n x)
  k₂ : I.k₂.Contains (kappaTwo n x)
  psi : I.psi.Contains (exitPsi n x)
  delta : I.delta.Contains (budget n x K)

theorem Check.sound {I : Hull} (hc : d.Check N I) (hz : |z| ≤ 1) :
    I.Contains n (d.c+d.v*z) (d.k+d.w*z) := by
  have h := hc.toReady.actual hz
  exact ⟨hc.h.mem hz h.h,hc.H.mem hz h.H,hc.ell.mem hz h.ell,hc.gap.mem hz h.gap,
    hc.mult.mem hz h.mult,hc.line.mem hz h.line,hc.k₁.mem hz h.k₁,hc.k₂.mem hz h.k₂,
    hc.psi.mem hz h.psi,hc.delta.mem hz h.delta⟩

end Input
end SphericalCovering.ChartQuotient
end
