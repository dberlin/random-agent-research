module

public import ChartProjection
public import ChartConcentration

@[expose] public section

/-! # Scalar envelopes for the chart radius

The six component bounds are shared across reference cells. The only
remaining variable in the radius estimate is the graph row norm `ρ`.
All tests below evaluate at endpoints, or at one affine tangent to the
positive quadratic term. -/
noncomputable section
namespace SphericalCovering.ChartRadiusBox
open Real Set

structure Box where
  a₁ : ℝ
  a₂ : ℝ
  a₃ : ℝ
  a₄ : ℝ
  a₅ : ℝ
  a₆ : ℝ

/-- The positive root of `z² + 2tz = b`. -/
def root (b t : ℝ) := √(b+t^2)-t

lemma root_pos {b t : ℝ} (hb : 0 < b) : 0 < root b t :=
  sub_pos.mpr (lt_sqrt_of_sq_lt (by linarith))

lemma root_eq {b t : ℝ} (hb : 0 ≤ b) : (root b t)^2+2*t*root b t = b := by
  unfold root
  linarith only [sq_sqrt (add_nonneg hb (sq_nonneg t))]

/-- Monotone in the radicand's free term, antitone in the damping term. -/
lemma scaled_root {b t β d s : ℝ} (hb : 0 < b) (hs : 0 < s) (hβ : s^2*b ≤ β) (hd : d ≤ s*t) :
    s*root b t ≤ root β d := by
  change s*root b t ≤ √(β+d^2)-d
  rw [le_sub_iff_add_le]
  apply le_sqrt_of_sq_le
  have he := mul_le_mul_of_nonneg_right hd (mul_pos hs (root_pos (t := t) hb)).le
  linarith only [hβ,he,congrArg (s^2*·) (root_eq (t := t) hb.le)]

namespace Box
variable {n : ℕ} {κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y R ρ W U b : ℝ} {q : Box}

/-- Componentwise comparisons, including the sign of the second (negative)
component. Neither the precision nor the source of the bounds is fixed. -/
structure Covers (q : Box) (n : ℕ) (κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ : ℝ) : Prop where
  dim : 0 < (n:ℝ)
  kappa : 0 < κ₀
  L : 0 ≤ L₀
  ell : 0 ≤ ℓ₀
  op : 0 ≤ ν
  deficit : 0 ≤ eκ
  mean : 0 ≤ eℓ
  fluct : 0 ≤ eL
  errT : 0 ≤ eT
  errJ : 0 ≤ eJ
  neg : q.a₂ < 0
  h₁ : eκ/κ₀ ≤ q.a₁
  h₂ : -(L₀*ℓ₀)/κ₀ ≤ q.a₂
  h₃ : ν*L₀*eℓ/κ₀ ≤ q.a₃
  h₄ : ν*eL/(2*√κ₀) ≤ q.a₄
  h₅ : eT/√κ₀ ≤ q.a₅
  h₆ : eJ/((n:ℝ)*κ₀) ≤ q.a₆

/-- Radius proposed from a scaled lower bound `b` on beta. -/
def radius (q : Box) (b y : ℝ) := q.a₅/root b q.a₄ + q.a₆*y/(root b q.a₄)^2

/-- The usual common interval with `W₂ ≤ 2`. -/
def beta (q : Box) (n : ℕ) (x y : ℝ) :=
  2-y^2/n-√2*q.a₁-q.a₂*x^2-q.a₃*y

structure Test (q : Box) (n : ℕ) (κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y R : ℝ) : Prop
    extends Covers q n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ where
  left : 0 ≤ x
  pos : 0 < q.beta n x y
  cap : q.radius (q.beta n x y) y ≤ R

/-- The exact expressions used by `ChartConcentration.radius_from_moments`,
after substituting the total projected graph weight. -/
def Bounds (n : ℕ) (κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ ρ W R : ℝ) : Prop :=
  let β := κ₀*(2-ρ^2/n)-eκ*√W+L₀*ℓ₀*ρ^2-ν*L₀*eℓ*ρ
  let σ := √(β+ν^2*eL^2/4)-ν*eL/2
  0 < β ∧ 0 < σ ∧ eT/σ + ρ*eJ/(n*σ^2) ≤ R

lemma Covers.reduce (h : q.Covers n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ)
    (hρ : 0 ≤ ρ) (hy : ρ ≤ y) (hb : 0 < b)
    (hβ : κ₀*b ≤ κ₀*(2-ρ^2/n)-eκ*√W+L₀*ℓ₀*ρ^2-ν*L₀*eℓ*ρ)
    (hR : q.radius b y ≤ R) : Bounds n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ ρ W R := by
  let β := κ₀*(2-ρ^2/n)-eκ*√W+L₀*ℓ₀*ρ^2-ν*L₀*eℓ*ρ
  let σ := √(β+ν^2*eL^2/4)-ν*eL/2
  have hk := h.kappa
  have hn := h.dim
  have h₄ := (div_le_iff₀ (by positivity)).mp h.h₄
  have h₅ := (div_le_iff₀ (by positivity)).mp h.h₅
  have h₆ := (div_le_iff₀ (by positivity)).mp h.h₆
  have hs : 0 < root b q.a₄ := root_pos hb
  have he : √κ₀*root b q.a₄ ≤ σ := by
    have he' := scaled_root (β := β) (d := ν*eL/2) (t := q.a₄) hb (sqrt_pos.mpr hk)
      (by rwa [sq_sqrt hk.le]) (by linarith only [h₄])
    exact he'.trans_eq (by unfold root σ; rw [div_pow,mul_pow]; norm_num)
  have hσ := (mul_pos (sqrt_pos.mpr hk) hs).trans_le he
  refine ⟨(mul_pos hk hb).trans_le hβ,hσ,le_trans (b := q.radius b y) ?_ hR⟩
  apply add_le_add
  · have h5 : 0 ≤ q.a₅ := (div_nonneg h.errT (sqrt_nonneg _)).trans h.h₅
    rw [div_le_div_iff₀ hσ hs]
    linarith only [mul_le_mul_of_nonneg_right h₅ hs.le,mul_le_mul_of_nonneg_left he h5]
  have h6 : 0 ≤ q.a₆ := (div_nonneg h.errJ (by positivity)).trans h.h₆
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,sq_sqrt hk.le] at hsq
  have hy' : 0 ≤ y := hρ.trans hy
  rw [div_le_div_iff₀ (mul_pos hn (sq_pos_of_pos hσ)) (sq_pos_of_pos hs)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hy h₆ h.errJ hy') (sq_nonneg (root b q.a₄)),
    mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n:ℝ)*q.a₆*y by positivity)]

lemma Covers.lower (h : q.Covers n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ)
    (hρ : 0 ≤ ρ) (hy : ρ ≤ y) (hW : W ≤ U) :
    κ₀*(2-y^2/n-√U*q.a₁-q.a₂*ρ^2-q.a₃*ρ) ≤
      κ₀*(2-ρ^2/n)-eκ*√W+L₀*ℓ₀*ρ^2-ν*L₀*eℓ*ρ := by
  have hk := h.kappa
  have h₁ := (div_le_iff₀ hk).mp h.h₁
  have h₂ := (div_le_iff₀ hk).mp h.h₂
  have h₃ := (div_le_iff₀ hk).mp h.h₃
  have h₄ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ hy 2) h.dim.le
  linarith only [mul_le_mul_of_nonneg_left h₄ hk.le,
    mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg U),mul_le_mul_of_nonneg_left (sqrt_le_sqrt hW) h.deficit,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg ρ),mul_le_mul_of_nonneg_right h₃ hρ]

lemma Covers.direct (h : q.Covers n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ)
    (hx : 0 ≤ x) (hρ : ρ ∈ Icc x y) :
    -q.a₂*x^2-q.a₃*y ≤ -q.a₂*ρ^2-q.a₃*ρ := by
  have h₃ : 0 ≤ q.a₃ := (div_nonneg (mul_nonneg (mul_nonneg h.op h.L) h.mean) h.kappa.le).trans h.h₃
  exact sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hρ.1 2) (neg_nonneg.mpr h.neg.le))
    (mul_le_mul_of_nonneg_left hρ.2 h₃)

theorem Test.bounds (h : q.Test n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y R)
    (hρ : ρ ∈ Icc x y) (hW : W ≤ 2) :
    Bounds n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ ρ W R := by
  have hp := h.left.trans hρ.1
  refine h.toCovers.reduce hp hρ.2 h.pos ?_ h.cap
  apply le_trans _ (h.toCovers.lower hp hρ.2 hW)
  apply mul_le_mul_of_nonneg_left _ h.kappa.le
  unfold beta
  linarith only [h.toCovers.direct h.left hρ]

/-! ### Sharper envelopes -/

/-- Minimum of the tangent line to `b₂ρ² - b₃ρ` on the closed interval. -/
def tangent (b₂ b₃ x y u : ℝ) :=
  min ((2*b₂*u-b₃)*x) ((2*b₂*u-b₃)*y) - b₂*u^2

lemma tangent_le {b₂ b₃ : ℝ} (hb : 0 ≤ b₂) (u : ℝ) (hρ : ρ ∈ Icc x y) :
    tangent b₂ b₃ x y u ≤ b₂*ρ^2-b₃*ρ := by
  have h : min ((2*b₂*u-b₃)*x) ((2*b₂*u-b₃)*y) ≤ (2*b₂*u-b₃)*ρ := by
    rcases le_total 0 (2*b₂*u-b₃) with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hρ.1 h)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_left hρ.2 h)
  unfold tangent
  linarith only [h,mul_nonneg hb (sq_nonneg (ρ-u))]

/-- Direct evaluation and the midpoint tangent are independent lower
bounds, so either one may make the positivity test succeed. -/
def fineBeta (q : Box) (n : ℕ) (x y U : ℝ) :=
  2-y^2/n-√U*q.a₁ + max (-q.a₂*x^2-q.a₃*y) (tangent (-q.a₂) q.a₃ x y ((x+y)/2))

structure Fine (q : Box) (n : ℕ) (κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y U R : ℝ) : Prop
    extends Covers q n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ where
  left : 0 ≤ x
  pos : 0 < q.fineBeta n x y U
  cap : q.radius (q.fineBeta n x y U) y ≤ R

theorem Fine.bounds (h : q.Fine n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y U R)
    (hρ : ρ ∈ Icc x y) (hW : W ≤ U) : Bounds n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ ρ W R := by
  have hp := h.left.trans hρ.1
  refine h.toCovers.reduce hp hρ.2 h.pos ?_ h.cap
  apply le_trans _ (h.toCovers.lower hp hρ.2 hW)
  apply mul_le_mul_of_nonneg_left _ h.kappa.le
  unfold fineBeta
  have he := max_le (h.toCovers.direct h.left hρ)
    (tangent_le (neg_nonneg.mpr h.neg.le) ((x+y)/2) hρ)
  linarith only [he]

/-- The direct weight `S` is largest at the left endpoint. -/
lemma weight_le (hx : 0 ≤ x) (hρ : x ≤ ρ) :
    2-ρ^2/(n:ℝ) ≤ 2-x^2/(n:ℝ) :=
  sub_le_sub_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hρ 2) (by positivity)) _

/-- Two-atom weight bound on the admissible row-norm interval. -/
lemma sharp_le (hx : 0 ≤ x) (hρ : x ≤ ρ) (hs : ρ^2 ≤ n) :
    1+(2-ρ^2/(n:ℝ)-1)^2 ≤ 1+(2-x^2/(n:ℝ)-1)^2 := by
  have h : ρ^2/n ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn]
    exact (div_le_one (by positivity : 0 < (n:ℝ))).mpr hs
  exact add_le_add le_rfl (pow_le_pow_left₀ (by linarith only [h])
    (sub_le_sub (weight_le hx hρ) le_rfl) 2)

/-- Fine test with the direct weight. No norm restriction is needed. -/
theorem Fine.direct (h : q.Fine n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y (2-x^2/n) R)
    (hρ : ρ ∈ Icc x y) :
    Bounds n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ ρ (2-ρ^2/n) R :=
  h.bounds hρ (weight_le h.left hρ.1)

/-- The sharper endpoint and midpoint test used in dimensions 44 and 45. -/
theorem Fine.sharp (h : q.Fine n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y (1+(2-x^2/n-1)^2) R)
    (hρ : ρ ∈ Icc x y) (hs : ρ^2 ≤ n) :
    Bounds n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ ρ (1+(2-ρ^2/n-1)^2) R :=
  h.bounds hρ (sharp_le h.left hρ.1 hs)

open ChartGaussian.Graph ChartProjection

/-- Interface to the actual weighted trace with no scalar weight hypothesis. -/
theorem Test.graph {A : Fin n → Fin n → ℝ} (h : q.Test n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y R)
    (hA : Normalized A) (hρ : rho A ∈ Icc x y) :
    let β := κ₀*(∑ i, w A i)-eκ*√(∑ i, w A i^2)+L₀*ℓ₀*rho A^2-ν*L₀*eℓ*rho A
    let σ := √(β+ν^2*eL^2/4)-ν*eL/2
    0 < β ∧ 0 < σ ∧ eT/σ + rho A*eJ/(n*σ^2) ≤ R := by
  rw [sum_w hA]
  exact h.bounds hρ ((w_sq_le hA).trans (sub_le_self _ (by positivity)))

theorem Fine.graph {A : Fin n → Fin n → ℝ}
    (h : q.Fine n κ₀ L₀ ℓ₀ ν eκ eℓ eL eT eJ x y (1+(2-x^2/n-1)^2) R)
    (hA : Normalized A) (hρ : rho A ∈ Icc x y) (hs : rho A^2 ≤ n) :
    let β := κ₀*(∑ i, w A i)-eκ*√(∑ i, w A i^2)+L₀*ℓ₀*rho A^2-ν*L₀*eℓ*rho A
    let σ := √(β+ν^2*eL^2/4)-ν*eL/2
    0 < β ∧ 0 < σ ∧ eT/σ + rho A*eJ/(n*σ^2) ≤ R := by
  rw [sum_w hA]
  exact h.bounds hρ ((w_sq_sharp hA).trans (sharp_le h.left hρ.1 hs))

end Box
end SphericalCovering.ChartRadiusBox
end
