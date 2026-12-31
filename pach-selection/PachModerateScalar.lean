module

public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

/-- Uniform upper factor for `M / D₀` on the moderate interval. -/
lemma moderate_denominator {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.275) :
    m / √((1-2*m^2)*(1-5*m^2)) ≤ (1+5*m^2)*m := by
  have hy : m^2 ≤ 0.075625 := by nlinarith
  have hp : 0 < (1-2*m^2)*(1-5*m^2) := mul_pos (by linarith) (by linarith)
  have he : 0 ≤ 3 - 35*m^2 - 75*(m^2)^2 + 250*(m^2)^3 := by
    linarith only [hy, pow_le_pow_left₀ (sq_nonneg m) hy 2,
      mul_nonneg (sq_nonneg (m^2-0.075)) (show 0 ≤ m^2+0.15 by positivity)]
  have h₁ : 1 ≤ (1+5*m^2)*√((1-2*m^2)*(1-5*m^2)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, sq_sqrt hp.le]
    linarith only [mul_nonneg (sq_nonneg m) he]
  rw [div_le_iff₀ (sqrt_pos.mpr hp)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hm]

lemma moderate_tail {m z p : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.275) (hz : 0 ≤ z)
    (hz' : z ≤ 1.379*m) (hp : 0 ≤ p) (hp' : p ≤ 2.41*m) :
    2*arcUpper z + arcUpper p ≤ 2*z+p+4.1*m^3 := by
  have h₅ : m^5 ≤ 0.075625*m^3 := by
    linarith only [mul_le_mul_of_nonneg_right (show m^2 ≤ 0.075625 by nlinarith) (pow_nonneg hm 3)]
  unfold arcUpper
  linarith only [pow_le_pow_left₀ hz hz' 3, pow_le_pow_left₀ hz hz' 5,
    pow_le_pow_left₀ hp hp' 3, pow_le_pow_left₀ hp hp' 5, h₅, pow_nonneg hm 3]

/-- Lower polynomial after replacing `1/(1+r)` by `1-r` in the integral. -/
def moderatePoly (m : ℝ) := m - 2.81*m^2 + 1.39*m^3 - 10.45*m^4 + 7.96*m^5

/-- Exact chord certificate, avoiding numerical integration and interval-split
roundoff checks on the moderate range. -/
lemma moderate_poly_lower {m : ℝ} (hm : 0.051 ≤ m) (hm' : m ≤ 0.275) :
    0.0433 < moderatePoly m := by
  let a : ℝ := 0.051
  let b : ℝ := 0.275
  let q₂ := 10.45 - (a+b)*7.96
  let q₁ := -1.39 + (a+b)*q₂ + a*b*7.96
  let q₀ := 2.81 + (a+b)*q₁ - a*b*q₂
  have he : (b-a)*moderatePoly m = (b-m)*moderatePoly a + (m-a)*moderatePoly b +
      (b-a)*(m-a)*(b-m)*(q₀+q₁*m+(q₂-7.96*m)*m^2) := by
    unfold moderatePoly q₀ q₁ q₂ a b
    ring
  have hq₀ : 0 < q₀ := by norm_num [q₀,q₁,q₂,a,b]
  have hq₁ : 0 < q₁ := by norm_num [q₁,q₂,a,b]
  have hq₂ : 0 < q₂-7.96*m := by unfold q₂ a b; linarith
  have ha : 0.0434 ≤ moderatePoly a := by norm_num [a,moderatePoly]
  have hb : 0.0434 ≤ moderatePoly b := by norm_num [b,moderatePoly]
  have hab : 0 < b-a := by norm_num [a,b]
  have ham : 0 ≤ m-a := sub_nonneg.mpr hm
  have hmb : 0 ≤ b-m := sub_nonneg.mpr hm'
  have hm₀ : 0 ≤ m := by linarith
  have hp : 0 ≤ (b-a)*(m-a)*(b-m)*(q₀+q₁*m+(q₂-7.96*m)*m^2) := by positivity
  apply lt_of_mul_lt_mul_left _ hab.le
  linarith only [he,hp,hab,mul_le_mul_of_nonneg_left ha hmb,mul_le_mul_of_nonneg_left hb ham]

end PachSelection.Orthant
