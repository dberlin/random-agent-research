module

public import ExteriorConeRight

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real MeasureTheory ConeTransfer Set

variable {s : Strip} {n : ℕ} {K T x y c : ℝ}

private lemma radicand_pos (hx : x^2 < (n:ℝ)) (y : ℝ) :
    0 < 1+(2*x*y+y^2)/(n:ℝ) := by
  have hn := (sq_nonneg x).trans_lt hx
  field_simp
  linarith only [hx,sq_nonneg (x+y)]

/-- The projection bound puts the polynomial argument in the unit interval
along the entire positive ray, including when the initial abscissa is negative. -/
theorem rayS_mem (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (hx : x^2 < (n:ℝ))
    (hfeas : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))) (hy : 0 ≤ y) :
    rayS n K T x y ∈ Icc (0:ℝ) 1 := by
  have hn := (sq_nonneg x).trans_lt hx
  have hk := (zero_lt_one.trans hs.2.1).le
  have ha := sub_nonneg.mpr ((div_le_one hn).mpr hs.bounds.2.2.1.le)
  have hb := sub_nonneg.mpr ((div_le_one hn).mpr hx.le)
  have he : (√K*(x+y)/n + √(1-K/n)*√(1-x^2/n))^2 +
      (√(1-K/n)*(x+y) - √K*√(1-x^2/n))^2/n = 1+(2*x*y+y^2)/(n:ℝ) := by
    rw [add_sq,sub_sq]
    simp only [div_pow,mul_pow,sq_sqrt hk,sq_sqrt ha,sq_sqrt hb]
    field_simp
    ring
  rw [sqrt_mul ha] at hfeas
  rw [rayS,rayY,mul_div_right_comm,← add_mul,angularZ,← div_eq_mul_inv]
  refine ⟨div_nonneg (add_nonneg hT.1 (by positivity)) (sqrt_nonneg _),
    (div_le_one (sqrt_pos.mpr (radicand_pos hx y))).mpr ?_⟩
  refine (add_le_add_left hfeas _).trans ?_
  rw [show √K*x/n + √(1-K/n)*√(1-x^2/n) + √K*y/n =
    √K*(x+y)/n + √(1-K/n)*√(1-x^2/n) by ring]
  exact le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans_eq he)

/-- Integrate an affine majorant in the column and projected coordinates. -/
private lemma affine_average (hn : 3 < (n:ℝ)) (hx : x^2 < (n:ℝ))
    {U : ℝ → ℝ} (hu : IntegrableOn (fun y => U y*angularKernel n x y) (Ioi 0))
    (a b d : ℝ) (h : ∀ y : ℝ, 0 < y →
      U y ≤ a + b*rayY n K x y + d*(rayV n K T x*angularZ n x y)) :
    rayAverage n x U ≤ a + b*rayAverage n x (rayY n K x) +
      d*(rayV n K T x*(angularN n x/angularM n x)) := by
  have hb : x ∈ SignedTangent.band n :=
    abs_lt.mp ((lt_sqrt (abs_nonneg _)).mpr (by rwa [sq_abs]))
  have hm := mass_pos_ray hn hb
  let w := angularKernel n x
  let r := rayV n K T x
  have hi : IntegrableOn w (Ioi 0) := Integrable.of_integral_ne_zero hm.ne'
  have hy : IntegrableOn (fun y => rayY n K x y*w y) (Ioi 0) := by
    simpa only [rayY,w,mul_assoc] using Diagonal.integrable hn hb
      (f := fun z => √K*z.2) (by fun_prop)
  have hz : IntegrableOn (fun y => angularZ n x y*w y) (Ioi 0) :=
    Diagonal.integrable hn hb continuous_fst
  have haj : IntegrableOn (fun y => a*w y + b*(rayY n K x y*w y)) (Ioi 0) :=
    (hi.const_mul a).add (hy.const_mul b)
  have he : IntegrableOn (fun y => a*w y + b*(rayY n K x y*w y) +
      (d*r)*(angularZ n x y*w y)) (Ioi 0) := haj.add (hz.const_mul _)
  have he' := integral_mono_ae hu he (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy'
    have hw : 0 ≤ w y := rpow_nonneg (radicand_pos hx y).le _
    exact (mul_le_mul_of_nonneg_right (h y hy') hw).trans_eq (by unfold r; ring))
  rw [integral_add haj (hz.const_mul _),integral_add (hi.const_mul a) (hy.const_mul b),
    integral_const_mul,integral_const_mul,integral_const_mul] at he'
  rw [rayAverage,div_le_iff₀ hm]
  refine he'.trans_eq ?_
  change a*angularM n x + b*(∫ y in Ioi (0:ℝ), rayY n K x y*w y) +
    (d*r)*angularN n x = _
  unfold rayAverage r w
  field_simp

/-- The two integral premises of `right`, with no mean bounds needed beyond
those on the column and the projected retained coordinate. -/
theorem right_integral (φ : Fields) (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x^2 < (n:ℝ)) (hfeas : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)))
    (hfields : ∀ u ∈ Icc (0:ℝ) 1, -(rightRow s).hNeg ≤ φ.H u ∧ φ.H u ≤ (rightRow s).hMax ∧
      |φ.C u| ≤ (rightRow s).cMax ∧ |φ.b u| ≤ (rightRow s).bMax)
    (hg : |φ.g T| ≤ 0.00001) (hF : φ.F T ≤ 1.00001) (hj : |φ.j T| ≤ 0.005)
    (hY : rayAverage n x (rayY n K x) ≤ 0.83*√K) (hV : 0 ≤ rayV n K T x)
    (hV' : rayV n K T x*(angularN n x/angularM n x) ≤ √K*x) :
    tangentValue n c x - φ.cost n K c T x ≤ 1.00001 + (rightRow s).hMax +
      (rightRow s).hNeg*0.83*√K + ((rightRow s).cMax+0.00001)*√K*x ∧
    |φ.aux s n K T x| ≤ (rightRow s).cMax*√K*(0.83+s.b.theta*x) + (rightRow s).bMax + 0.005 := by
  have hn : 3 < (n:ℝ) := by linarith [hs.1]
  have hb : x ∈ SignedTangent.band n :=
    abs_lt.mp ((lt_sqrt (abs_nonneg _)).mpr (by rwa [sq_abs]))
  let S := rayS n K T x
  let Y := rayY n K x
  let V (y : ℝ) := rayV n K T x*angularZ n x y
  let U (y : ℝ) := (S y-Y y)*φ.H (S y) + V y*φ.C (S y) + (φ.F T + φ.g T*V y)
  let W (y : ℝ) := Y y*φ.C (S y) - φ.b (S y) + s.b.theta*(V y*φ.C (S y)) - φ.j T
  have hH := φ.hH
  have hC := φ.hC
  have hB := φ.hb
  have hu : IntegrableOn (fun y => U y*angularKernel n x y) (Ioi 0) := by
    simpa only [U,S,Y,V,rayS,rayY,mul_assoc] using Diagonal.integrable hn hb
      (f := fun z => (T*z.1+√K*z.2/n-√K*z.2)*φ.H (T*z.1+√K*z.2/n) +
        rayV n K T x*z.1*φ.C (T*z.1+√K*z.2/n) + (φ.F T+φ.g T*(rayV n K T x*z.1))) (by fun_prop)
  have hw : IntegrableOn (fun y => |W y| * angularKernel n x y) (Ioi 0) := by
    simpa only [W,S,Y,V,rayS,rayY,mul_assoc] using Diagonal.integrable hn hb
      (f := fun z => |√K*z.2*φ.C (T*z.1+√K*z.2/n) - φ.b (T*z.1+√K*z.2/n) +
        s.b.theta*(rayV n K T x*z.1*φ.C (T*z.1+√K*z.2/n)) - φ.j T|) (by fun_prop)
  have hpos : 0 ≤ (rightRow s).hMax ∧ 0 ≤ (rightRow s).hNeg ∧
      0 ≤ (rightRow s).cMax ∧ 0 ≤ s.b.theta := by cases s <;> norm_num [rightRow,Strip.b]
  obtain ⟨hh,hn₀,hc,hθ⟩ := hpos
  have hpoint (y : ℝ) (hy : 0 < y) :
      U y ≤ 1.00001+(rightRow s).hMax + (rightRow s).hNeg*Y y + ((rightRow s).cMax+0.00001)*V y ∧
      |W y| ≤ (rightRow s).bMax+0.005 + (rightRow s).cMax*Y y + ((rightRow s).cMax*s.b.theta)*V y := by
    have hS : S y ∈ Icc (0:ℝ) 1 := rayS_mem hs hT hx hfeas hy.le
    have hy₀ : 0 ≤ Y y := by unfold Y rayY angularZ; positivity
    have hv₀ : 0 ≤ V y := mul_nonneg hV (inv_nonneg.mpr (sqrt_nonneg _))
    obtain ⟨hl,hm,hc',hb'⟩ := hfields _ hS
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp hc').2 hv₀
    constructor
    · unfold U
      linarith only [mul_le_mul hm hS.2 hS.1 hh,mul_le_mul_of_nonneg_left hl hy₀,hv,hF,
        mul_le_mul_of_nonneg_right (abs_le.mp hg).2 hv₀]
    unfold W
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hc').1 hy₀
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hc').2 hy₀
    have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.mp hc').1 hv₀) hθ
    have h₄ := mul_le_mul_of_nonneg_left hv hθ
    constructor <;> linarith only [h₁,h₂,h₃,h₄,abs_le.mp hb',abs_le.mp hj]
  change tangentValue n c x - (tangentValue n c x-rayAverage n x U) ≤ _ ∧ |rayAverage n x W| ≤ _
  rw [sub_sub_cancel]
  constructor
  · have ha := affine_average (K := K) (T := T) hn hx hu (1.00001+(rightRow s).hMax)
      (rightRow s).hNeg ((rightRow s).cMax+0.00001) (fun y hy => (hpoint y hy).1)
    linarith only [ha,mul_le_mul_of_nonneg_left hY hn₀,
      mul_le_mul_of_nonneg_left hV' (show 0 ≤ (rightRow s).cMax+0.00001 by positivity)]
  have hwa : |rayAverage n x W| ≤ rayAverage n x (fun y => |W y|) := by
    rw [rayAverage,rayAverage,abs_div,abs_of_pos (mass_pos_ray hn hb)]
    apply div_le_div_of_nonneg_right _ (mass_pos_ray hn hb).le
    refine abs_integral_le_integral_abs.trans_eq (integral_congr_ae ?_)
    filter_upwards with y
    rw [abs_mul,abs_of_nonneg (show 0 ≤ angularKernel n x y from rpow_nonneg (radicand_pos hx y).le _)]
  have ha := affine_average (K := K) (T := T) (U := fun y => |W y|) hn hx hw
    ((rightRow s).bMax+0.005) (rightRow s).cMax ((rightRow s).cMax*s.b.theta)
    (fun y hy => (hpoint y hy).2)
  linarith only [hwa,ha,mul_le_mul_of_nonneg_left hY hc,mul_le_mul_of_nonneg_left hV' (mul_nonneg hc hθ)]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
