module

public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Real

/-- Degree-five univariate Bernstein rows of the squared needle test. -/
def row (x a b c d e f : ℝ) :=
  a*(1-x)^5+5*b*x*(1-x)^4+10*c*x^2*(1-x)^3+10*d*x^3*(1-x)^2+5*e*x^4*(1-x)+f*x^5

lemma row_nonneg {x a b c d e f : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    0 ≤ row x a b c d e f := by
  have hx₁ := hx.1
  have hx₂ := sub_nonneg.mpr hx.2
  unfold row; positivity

lemma bernstein (v u : ℝ) :
    50*((3*v^2+2*(v*u)*(1-v^2))*(1+v)^2-12*(v*u)^2*(1+v-v*u)^2) =
      row v 0 (row u 0 4 8 12 16 20) (row u 15 27 33 33 27 15)
        (row u 75 99 93 69 39 15) (row u 240 272 208 120 56 40) (row u 600 600 360 120 0 0) := by
  unfold row; ring

lemma polynomial_nonneg {v z : ℝ} (hz : 0 ≤ z) (hzv : z ≤ v) (hv : v ≤ 1) :
    0 ≤ (3*v^2+2*z*(1-v^2))*(1+v)^2-12*z^2*(1+v-z)^2 := by
  rcases (hz.trans hzv).eq_or_lt with he|he
  · have h : z = 0 := by linarith only [he,hz,hzv]
    rw [← he,h]; norm_num
  have hu : z/v ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hz he.le,(div_le_one he).mpr hzv⟩
  have hh := bernstein v (z/v)
  rw [mul_div_cancel₀ _ he.ne'] at hh
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 50 by norm_num)
  rw [hh]
  apply row_nonneg ⟨he.le,hv⟩ (by norm_num) <;> apply row_nonneg hu <;> norm_num

lemma root_bound {v z A : ℝ} (hz : 0 ≤ z) (hzv : z ≤ v) (hv : v ≤ 1)
    (hA : v^2+(1-v^2)*2*z/3 ≤ 1-A^2) : 2*z-2*z^2/(1+v) ≤ √(1-A^2) := by
  have hv₀ := hz.trans hzv
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ hA
  field_simp
  linarith only [polynomial_nonneg hz hzv hv]

lemma support_half {t : ℝ} (ht : 0 ≤ t) (h : (1-t^2)/2 ≤ (1+t^3)/3) : 1/2 ≤ t := by
  by_contra! hh
  linarith only [h,mul_pos (show 0 < 1-2*t by linarith only [hh]) (show 0 < (1+t)^2 by positivity)]

lemma quartic {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    0 ≤ 7-17*t+2*t^2+15*t^3-5*t^4 := by
  let z := t-2/3
  have hz : 17 ≤ 56/3+5*z/3-5*z^2 := by
    unfold z
    linarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht'),ht,ht']
  have he : 7-17*t+2*t^2+15*t^3-5*t^4 = 1/81-7*z/27+(56/3+5*z/3-5*z^2)*z^2 := by
    unfold z; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg z),sq_nonneg (z-7/(34*27))]

lemma third_moment {t : ℝ} (ht : 1/2 ≤ t) (ht' : t ≤ 1) :
    (-1+3*t-3*t^3+t^4)/(10*(1-t+t^2)) ≤ 0.04 := by
  apply (div_le_iff₀ (by linarith only [sq_nonneg (t-1/2)] : 0 < 10*(1-t+t^2))).mpr
  linarith only [quartic ht ht']

lemma cubic_constant : 4/(3*π)*0.04 < 0.017 := by
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [Real.pi_gt_d4]

end PachSelection.Orthant.Needle
