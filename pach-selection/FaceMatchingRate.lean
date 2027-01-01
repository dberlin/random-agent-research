module

public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Real

/-- Tangent-line integration for the inverse tangent. The tangency point
is the mean of the squared coordinate on the segment. -/
lemma arctan_gain {x y : ℝ} (hxy : x ≤ y) :
    y-x ≤ (arctan y-arctan x)*(1+(x^2+x*y+y^2)/3) := by
  let a := 1+(x^2+x*y+y^2)/3
  have ha : 0 < a := by unfold a; linarith only [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  let f := fun z : ℝ => arctan z*a^2 - 2*a*z + (z+z^3/3)
  have h : f x ≤ f y := by
    apply endpoint_comparison hxy
    intro z _
    have hh := (((Real.hasDerivAt_arctan z).mul_const (a^2)).sub
      ((hasDerivAt_id' z).const_mul (2*a))).add ((hasDerivAt_id' z).add
      (((hasDerivAt_id' z).pow 3).div_const 3))
    refine ⟨_,?_,hh⟩
    norm_num
    have hp := div_nonneg (sq_nonneg (a-(1+z^2))) (show 0 ≤ 1+z^2 by positivity)
    apply hp.trans_eq
    field_simp
    ring
  have he : y+y^3/3-(x+x^3/3) = (y-x)*a := by unfold a; ring
  change y-x ≤ (arctan y-arctan x)*a
  apply le_of_mul_le_mul_right _ ha
  unfold f at h
  linarith only [h,he]

def theta (y : ℝ) := π/2-arctan y

lemma theta_pos (y : ℝ) : 0 < theta y := sub_pos.mpr (Real.arctan_lt_pi_div_two y)

/-- The positive-mean branch decreases strictly in the numerator. -/
lemma theta_anti : StrictAnti theta := fun _ _ h =>
  sub_lt_sub_left (Real.arctan_strictMono h) _

lemma theta_deriv_sign (y : ℝ) : y/(1+y^2) ≤ theta y := by
  have hu : 0 ≤ theta y := (theta_pos y).le
  have hf : sin (theta y)*cos (theta y) ≤ theta y := by
    have h := Real.sin_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu)
    rw [Real.sin_two_mul] at h
    linarith only [h]
  have he : sin (theta y)*cos (theta y) = y/(1+y^2) := by
    rw [theta,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub,Real.cos_arctan,Real.sin_arctan]
    have h : 0 < 1+y^2 := by positivity
    have hs : 0 < √(1+y^2) := by positivity
    field_simp
    nlinarith only [congrArg (fun u => y*u) (Real.sq_sqrt h.le)]
  rwa [he] at hf

lemma theta_scale {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (L : ℝ) :
    theta (L/b)/b ≤ theta (L/a)/a := by
  let f := fun v : ℝ => -(theta (L/v)/v)
  suffices h : f a ≤ f b by exact neg_le_neg_iff.mp h
  apply endpoint_comparison hab
  intro v hv
  have h := ha.trans_le hv.1
  have hd := (hasDerivAt_const v L).div (hasDerivAt_id' v) h.ne'
  have hd' := ((Real.hasDerivAt_arctan (L/v)).comp v hd).const_sub (π/2)
  refine ⟨_,?_,(hd'.div (hasDerivAt_id' v) h.ne').neg⟩
  have hs := theta_deriv_sign (L/v)
  apply (div_nonneg (sub_nonneg.mpr hs) (sq_nonneg v)).trans_eq
  simp only [theta,Function.comp_apply]
  field_simp
  ring

lemma positive_mean {D L M a b : ℝ} (hd : 0 < D) (ha : 0 < a) (hab : a ≤ b) (hl : L < M) :
    theta (M/(D*b))/b < theta (L/(D*a))/a := by
  rw [show M/(D*b) = M/D/b by ring,show L/(D*a) = L/D/a by ring]
  exact (theta_scale ha hab (M/D)).trans_lt (div_lt_div_of_pos_right
    (theta_anti (div_lt_div_of_pos_right (div_lt_div_of_pos_right hl hd) ha)) ha)

/-- The nonpositive-mean branch of the analytic comparison. The input is
exactly the scalar sufficient inequality, before any interval estimates. -/
theorem nonpositive_mean {D L M a b d R h : ℝ} (hd : 0 < D) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < d) (hh : 0 ≤ h) (hM : M-L = d*R) (hn : (a-b)*(a+b) = 2*h*d)
    (hs : h*a*theta (M/(D*b))*D*(1+((L/(D*a))^2+(L/(D*a))*(M/(D*b))+(M/(D*b))^2)/3) <
      R*b*(a+b)/2+h*M) : theta (M/(D*b))/b < theta (L/(D*a))/a := by
  let x := L/(D*a)
  let y := M/(D*b)
  let q := 1+(x^2+x*y+y^2)/3
  have hq : 0 < q := by unfold q; linarith only [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  have hx : D*a*x = L := mul_div_cancel₀ _ (mul_pos hd ha).ne'
  have hy : D*b*y = M := mul_div_cancel₀ _ (mul_pos hd hb).ne'
  have h₁ : 0 ≤ a-b := nonneg_of_mul_nonneg_left (by rw [hn]; positivity) (add_pos ha hb)
  change h*a*theta y*D*q < _ at hs
  have h₂ : (a-b)*theta y*q < b*(y-x) := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ D*a*(a+b) by positivity)
    linarith only [mul_lt_mul_of_pos_left hs hp,congrArg (fun z => z*(a*theta y*D*q)) hn,
      congrArg (fun z => z*(b*(a+b))) hM,congrArg (fun z => z*M) hn,
      congrArg (fun z => z*(b*(a+b))) hx,congrArg (fun z => z*(a*(a+b))) hy]
  have h₃ : x ≤ y := by
    have h₀ := lt_of_le_of_lt (mul_nonneg (mul_nonneg h₁ (theta_pos y).le) hq.le) h₂
    exact (sub_pos.mp (pos_of_mul_pos_right h₀ hb.le)).le
  have h₄ : y-x ≤ (theta x-theta y)*q := by
    rw [show theta x-theta y = arctan y-arctan x by unfold theta; ring]
    exact arctan_gain h₃
  change theta y/b < theta x/a
  rw [div_lt_div_iff₀ hb ha]
  apply lt_of_mul_lt_mul_right _ hq.le
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ hb.le]

end PachSelection.Orthant.Matching
