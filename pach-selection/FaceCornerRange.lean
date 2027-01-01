module

public import PachArcsineBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Disphenoid
open Real

/-- Odd extension of the fifth-degree arcsine envelope. Only the positive
part of the correction is required for an upper bound. -/
def upperArc (x : ℝ) := x+x^3/6+0.124*(max 0 x)^5

lemma arc_bound {x : ℝ} (hx : |x| ≤ 0.663) : arcsin x ≤ upperArc x := by
  rcases le_total 0 x with h|h
  · rw [upperArc,max_eq_right h]
    exact arcsin_quintic h (le_abs_self x |>.trans hx)
  have hc := arcsin_cubic (neg_nonneg.mpr h) (by linarith only [(abs_le.mp hx).1])
  rw [arcsin_neg] at hc
  rw [upperArc,max_eq_left h]
  linarith only [hc]

lemma arccos_range {x l r : ℝ} (h : l ≤ x) (h' : x ≤ r) (hl : |l| ≤ 0.663) (hr : |r| ≤ 0.663) :
    1.57079-upperArc r ≤ arccos x ∧ arccos x ≤ 1.57080+upperArc (-l) := by
  have h₁ := (Real.arcsin_le_arcsin h').trans (arc_bound hr)
  have h₂ := (Real.arcsin_le_arcsin (neg_le_neg h)).trans (arc_bound (by rwa [abs_neg]))
  rw [arcsin_neg] at h₂
  rw [arccos]
  constructor
  · linarith only [h₁,Real.pi_gt_d6]
  linarith only [h₂,Real.pi_lt_d6]

/-- Directed bounds for the rate factors in both scalar tests. The
positive denominator is a square-root bracket in rational arithmetic. -/
lemma arccos_quotient {x l r t p q : ℝ} (h : l ≤ x) (h' : x ≤ r)
    (hl : |l| ≤ 0.663) (hr : |r| ≤ 0.663) (hp : 0 < p) (hp' : p^2 ≤ t) (hq : 0 ≤ q) (hq' : t ≤ q^2) :
    (1.57079-upperArc r)/q ≤ arccos x/√t ∧ arccos x/√t ≤ (1.57080+upperArc (-l))/p := by
  have he := arccos_range h h' hl hr
  have h₁ := Real.le_sqrt_of_sq_le hp'
  have h₂ := Real.sqrt_le_iff.mpr ⟨hq,hq'⟩
  exact ⟨(div_le_div_of_nonneg_right he.1 ((hp.trans_le h₁).trans_le h₂).le).trans
      (div_le_div_of_nonneg_left (arccos_nonneg _) (hp.trans_le h₁) h₂),
    (div_le_div_of_nonneg_left (arccos_nonneg _) hp h₁).trans (div_le_div_of_nonneg_right he.2 hp.le)⟩

lemma endpoint_arithmetic {x y Z U zl zr ul ur xp xq yp yq : ℝ}
    (hz : zl ≤ Z) (hz' : Z ≤ zr) (hu : ul ≤ U) (hu' : U ≤ ur)
    (h₁ : |zl| ≤ 0.663) (h₂ : |zr| ≤ 0.663) (h₃ : |ul| ≤ 0.663) (h₄ : |ur| ≤ 0.663)
    (hp : 0 < xp) (hp' : xp^2 ≤ 1-x^2) (hq : 0 ≤ xq) (hq' : 1-x^2 ≤ xq^2)
    (hp₁ : 0 < yp) (hp₂ : yp^2 ≤ 1-y^2) (hq₁ : 0 ≤ yq) (hq₂ : 1-y^2 ≤ yq^2) :
    2*((1.57079-upperArc zr)/xq)-1.735*((1.57080+upperArc (-ul))/yp) ≤
      2*arccos Z/√(1-x^2) - 1.735*arccos U/√(1-y^2) := by
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [(arccos_quotient hz hz' h₁ h₂ hp hp' hq hq').1,
    (arccos_quotient hu hu' h₃ h₄ hp₁ hp₂ hq₁ hq₂).2]

end PachSelection.Orthant.Disphenoid
