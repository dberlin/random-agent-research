module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # A rational bound for the shifted exponential third moment

Use a tangent to the three-halves power of the second moment. On the
central interval the tangent is fixed near the maximum, so a fifth-degree
Taylor lower bound on `exp y` suffices. Outside it the tangent at the
squared shift itself gives a cubic majorant for the numerator. -/
namespace SphericalCovering.SignedExponential
open Real

variable {y : ℝ}

private lemma tangent (x a : ℝ) (ha : 0 ≤ a) :
    (3*a*(1+x^2) - a^3)/2 ≤ (√(1+x^2))^3 := by
  let r := √(1+x^2)
  have he : r^2 = 1+x^2 := sq_sqrt (by positivity)
  have hp : 0 ≤ (r-a)^2*(2*r+a) := by unfold r; positivity
  change _ ≤ r^3
  rw [← he]
  linarith only [hp]

/-- Absolute third moment when the shift does not cross the positive ray. -/
theorem nonpos (hy : y ≤ 0) :
    6 - 6*y + 3*y^2 - y^3 ≤ 2.67 * (√(1+(y-1)^2))^3 := by
  have hx : 1 ≤ 1-y := by linarith
  have h := tangent (y-1) (1-y) (by linarith)
  linarith only [h,hx,one_le_pow₀ hx (n := 3)]

private noncomputable def T (y : ℝ) := 1+y+y^2/2+y^3/6+y^4/24+y^5/120

private lemma taylor (hy : 0 ≤ y) : T y ≤ exp y := by
  have h := sum_le_exp_of_nonneg hy 6
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  exact h

private noncomputable def D (y : ℝ) :=
  2.67*((3*1.05*(1+(y-1)^2)-1.05^3)/2) - ((y-1)^3+3*(y-1)-2)

/-- Polynomial certificate on `[0,2]`. After division by `(y-2/3)²`,
the negative leading term is absorbed by `y³(8-y³)`. The second square
at `0.64` pays for the linear remainder. -/
private lemma certificate (hy : 0 ≤ y) (hu : y ≤ 2) : 12 ≤ D y * T y := by
  have h : 0 ≤ 8-y^3 := by linarith only [pow_le_pow_left₀ hy hu 3]
  have sqn := sq_nonneg (y-2/3)
  unfold D T
  linarith only [sq_nonneg (y-0.64),sqn,mul_nonneg sqn hy,
    mul_nonneg sqn (sq_nonneg y),mul_nonneg sqn (pow_nonneg hy 3),
    mul_nonneg sqn (pow_nonneg hy 4),mul_nonneg sqn (pow_nonneg hy 5),
    mul_nonneg sqn (mul_nonneg (pow_nonneg hy 3) h)]

/-- Absolute third moment for a shifted unit exponential with a zero in
its support, compared to the cube of its second norm. -/
theorem nonneg (hy : 0 ≤ y) :
    12 * exp (-y) + (y-1)^3 + 3*(y-1) - 2 ≤ 2.67 * (√(1+(y-1)^2))^3 := by
  rcases le_total y 2 with hu|hu
  · have hc := certificate hy hu
    have ht : 0 < T y := by unfold T; positivity
    have hd := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ) < 12) hc) ht.le
    have he : 12*exp (-y) ≤ D y := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      exact hc.trans (mul_le_mul_of_nonneg_left (taylor hy) hd.le)
    unfold D at he
    linarith only [he,tangent (y-1) 1.05 (by norm_num)]
  have ht : 5 ≤ T y := by
    unfold T
    linarith only [hu,pow_le_pow_left₀ (by norm_num) hu 2,pow_nonneg hy 3,
      pow_nonneg hy 4,pow_nonneg hy 5]
  have he : 12*exp (-y) ≤ 12/5 := by
    rw [exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (ht.trans (taylor hy))
  have hx : 1 ≤ y-1 := by linarith
  linarith only [he,hx,one_le_pow₀ hx (n := 3),tangent (y-1) (y-1) (by linarith)]

end SphericalCovering.SignedExponential
