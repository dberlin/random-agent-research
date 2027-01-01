module

public import FaceMatchingBox

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Real

lemma theta_upper {z : ℝ} (hz : 0 ≤ z) : arctan z ≤ z := by
  have h : (0:ℝ)-arctan 0 ≤ z-arctan z := by
    apply endpoint_comparison (f := fun t => t-arctan t) hz
    intro x _
    refine ⟨_,?_,(hasDerivAt_id' x).sub (Real.hasDerivAt_arctan x)⟩
    have hx : 0 < 1+x^2 := by positivity
    rw [sub_nonneg,one_div,inv_le_one₀ hx]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [arctan_zero,sub_zero] at h
  exact sub_nonneg.mp h

lemma reciprocal_hull {l d u T : ℝ} (hl : 0 < l) (hld : l ≤ d) (hdu : d ≤ u) :
    d+T/d ≤ max (l+T/l) (u+T/u) := by
  have hd := hl.trans_le hld
  have hu := hd.trans_le hdu
  rcases le_total T (d*u) with h|h
  · refine le_max_of_le_right ?_
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hdu) (sub_nonneg.mpr h)]
  refine le_max_of_le_left ?_
  have h' := (mul_le_mul_of_nonneg_left (hld.trans hdu) hd.le).trans h
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hld) (sub_nonneg.mpr h')]

lemma abs_quotient {x X u U d : ℝ} (hx : |x| ≤ X) (hu : 0 < U) (hu' : U ≤ u) (hd : 0 < d) :
    |x/(d*u)| ≤ X/U/d := by
  have hu₁ := hu.trans_le hu'
  rw [abs_div,abs_of_pos (mul_pos hd hu₁),show |x|/(d*u) = |x|/u/d by ring]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_left (abs_nonneg x) hu hu').trans
    (div_le_div_of_nonneg_right hx hu.le)) hd.le

lemma square_mean_bound {x y X Y d : ℝ} (hx : |x| ≤ X/d) (hy : |y| ≤ Y/d) (hd : 0 < d) :
    d*(1+(x^2+x*y+y^2)/3) ≤ d+((X^2+Y^2+X*Y)/3)/d := by
  have h₁ := sq_le_sq.mpr (hx.trans (le_abs_self _))
  have h₂ := sq_le_sq.mpr (hy.trans (le_abs_self _))
  have h₃ : x*y ≤ X/d*(Y/d) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have he : d*(1+((X/d)^2+(X/d)*(Y/d)+(Y/d)^2)/3) = d+((X^2+Y^2+X*Y)/3)/d := by
    field_simp; ring
  rw [← he]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃]) hd.le

/-- Upper-enclosure step for the box table. All endpoint values are
parameters, so a rational square-root bracket can replace any extremum. -/
lemma negative_enclosure {h H R r D d e L M N E G a b U V W : ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ H) (hr : 0 ≤ r) (hr' : r ≤ R)
    (hd : 0 < d) (hd' : d ≤ D) (he : D ≤ e) (hu : 0 < U) (hu' : U ≤ b)
    (hv : 0 < V) (hv' : V ≤ a) (hw : a ≤ W) (hl : |L| ≤ E) (hm : |M| ≤ G)
    (hn : 0 ≤ N) (hn' : -M ≤ N)
    (ht : let T := ((E/V)^2+(G/U)^2+(E/V)*(G/U))/3
          H*W*(1.571+N/(U*d))*max (d+T/d) (e+T/e) < r*U*(U+V)/2-H*N) :
    let x := L/(D*a)
    let y := M/(D*b)
    h*a*theta y*D*(1+(x^2+x*y+y^2)/3) < R*b*(a+b)/2+h*M := by
  let x := L/(D*a)
  let y := M/(D*b)
  let T := ((E/V)^2+(G/U)^2+(E/V)*(G/U))/3
  have hD := hd.trans_le hd'
  have ha := hv.trans_le hv'
  have hb := hu.trans_le hu'
  have hw' := ha.trans_le hw
  have h₁ : -y ≤ N/(U*d) := by
    unfold y
    rw [← neg_div]
    exact (div_le_div_of_nonneg_right hn' (mul_pos hD hb).le).trans
      (div_le_div_of_nonneg_left hn (mul_pos hu hd) ((mul_le_mul hu' hd' hd.le hb.le).trans_eq (mul_comm b D)))
  have h₂ : theta y ≤ 1.571+N/(U*d) := by
    have hq := (arctan_strictMono.monotone h₁).trans (theta_upper (by positivity))
    rw [arctan_neg] at hq
    unfold theta; linarith only [hq,Real.pi_lt_d4]
  have h₃ : D*(1+(x^2+x*y+y^2)/3) ≤ max (d+T/d) (e+T/e) := by
    exact (square_mean_bound (abs_quotient hl hv hv' hD) (abs_quotient hm hu hu' hD) hD).trans
      (reciprocal_hull hd hd' he)
  have h₄ := mul_le_mul (mul_le_mul hh' hw ha.le (hh.trans hh')) h₂ (theta_pos y).le
    (mul_nonneg (hh.trans hh') hw'.le)
  have h₅ := mul_le_mul h₄ h₃ (mul_nonneg hD.le
    (by linarith only [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]))
    (mul_nonneg (mul_nonneg (hh.trans hh') hw'.le) ((theta_pos y).le.trans h₂))
  have h₆ : h*(-M) ≤ H*N := (mul_le_mul_of_nonneg_left hn' hh).trans
    (mul_le_mul_of_nonneg_right hh' hn)
  have h₇ := mul_le_mul (mul_le_mul hr' hu' hu.le (hr.trans hr')) (add_le_add hu' hv')
    (add_nonneg hu.le hv.le) (mul_nonneg (hr.trans hr') hb.le)
  change H*W*(1.571+N/(U*d))*max (d+T/d) (e+T/e) < _ at ht
  change h*a*theta y*D*(1+(x^2+x*y+y^2)/3) < _
  linarith only [h₅,h₆,h₇,ht]

end PachSelection.Orthant.Matching
