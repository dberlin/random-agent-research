module

public import PachTriangleVariance
public import PachTriangleArc

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

def edgeE (r w : ℝ) := (r-w^2)/(1-w^2)
def edgeF (r w : ℝ) := w*(1-r)/(1-w^2)

lemma edge_coefficients {r w : ℝ} (hw : 0 ≤ w) (hwr : w ≤ r) (hr : r ≤ 0.275) :
    r/(1+r) ≤ 0.216 ∧ r/(1+r) ≤ edgeE r w ∧ edgeE r w ≤ 0.275 ∧
      0 ≤ edgeF r w ∧ edgeF r w ≤ 0.275 := by
  have hr₀ := hw.trans hwr
  have h₁ : 0 < 1+r := by positivity
  have h₂ : 0 < 1-w^2 := by nlinarith
  have h₃ : w^2 ≤ r := by nlinarith
  unfold edgeE edgeF
  refine ⟨?_,?_,le_trans (b := r) ?_ hr, div_nonneg (mul_nonneg hw (by linarith)) h₂.le,
    le_trans (b := w) ?_ (hwr.trans hr)⟩
  · rw [div_le_iff₀ h₁]; linarith
  · rw [div_le_div_iff₀ h₁ h₂]; linarith only [pow_le_pow_left₀ hw hwr 2]
  · rw [div_le_iff₀ h₂]; linarith only [mul_nonneg (sq_nonneg w) (show 0 ≤ 1-r by linarith)]
  · rw [div_le_iff₀ h₂]; linarith only [mul_le_mul_of_nonneg_left h₃ hw]

lemma denominator_min {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.275) : 0.72 ≤ D₀ m := by
  have h := pow_le_pow_left₀ hm hm' 2
  apply le_sqrt_of_sq_le
  refine le_trans (b := 0.84875*0.621875) (by norm_num) ?_
  exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)

def massAt (m b : ℝ) := (m-b)/(3*m)

lemma mass_constraints {m b c d : ℝ} (hm : 0 < m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (hs : b+c+d = 0) : 0 ≤ massAt m b ∧ 0 ≤ massAt m c ∧ 0 ≤ massAt m d ∧
    massAt m b + massAt m c + massAt m d = 1 := by
  unfold massAt
  refine ⟨div_nonneg (sub_nonneg.mpr hb) (by positivity),div_nonneg (sub_nonneg.mpr hc) (by positivity),
    div_nonneg (sub_nonneg.mpr hd) (by positivity),?_⟩
  rw [← add_div,← add_div,div_eq_iff (by positivity)]
  linarith

lemma arm_eq {m : ℝ} (hm : 0 < m) (b : ℝ) : b = m - 3*m*massAt m b := by
  rw [massAt,mul_div_cancel₀ _ (by positivity : 3*m ≠ 0)]
  ring

lemma numerator_first {m b c d g D : ℝ} (hm : 0 < m) (hm' : m ≤ 0.275)
    (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0) (hg : 0 ≤ g) (hg' : g ≤ 0.216)
    (hD : D₀ m ≤ D) :
    (d+g*(b-c))/D ≤ massAt m b*((1-3*g)*(m/D₀ m)) + massAt m c*((1+3*g)*(m/D₀ m)) := by
  obtain ⟨ha,ha',ha'',he⟩ := mass_constraints hm hb hc hd hs
  have hD₀ : 0 < D₀ m := by linarith [denominator_min hm.le hm']
  rw [div_le_iff₀ (hD₀.trans_le hD)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (add_nonneg
    (mul_nonneg ha (mul_nonneg (by linarith) (by positivity)))
    (mul_nonneg ha' (by positivity))))
  have h : d+g*(b-c) ≤ (massAt m b*(1-3*g) + massAt m c*(1+3*g))*m := by
    linarith only [mul_nonneg ha'' hm.le,congrArg (fun t => t*m) he,arm_eq hm d,
      congrArg (fun t => g*t) (arm_eq hm b),congrArg (fun t => g*t) (arm_eq hm c)]
  exact h.trans_eq (by field_simp)

lemma numerator_second {m b c d E F D : ℝ} (hm : 0 < m) (hm' : m ≤ 0.275)
    (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0)
    (he : 0 ≤ E) (he' : E ≤ 0.275) (hf : 0 ≤ F) (hf' : F ≤ 0.275) (hD : D₀ m ≤ D) :
    (c+E*b-F*d)/D ≤ massAt m b*((1-(2*E+F))*(m/D₀ m)) + massAt m d*((1+E+2*F)*(m/D₀ m)) := by
  obtain ⟨ha,hβ,hγ,h₁⟩ := mass_constraints hm hb hc hd hs
  have hD₀ : 0 < D₀ m := by linarith [denominator_min hm.le hm']
  rw [div_le_iff₀ (hD₀.trans_le hD)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (add_nonneg
    (mul_nonneg ha (mul_nonneg (by linarith) (by positivity))) (mul_nonneg hγ (by positivity))))
  have h : c+E*b-F*d ≤ (massAt m b*(1-(2*E+F)) + massAt m d*(1+E+2*F))*m := by
    have hw := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ hm.le) (show -2+E-F ≤ 0 by linarith)
    have hz := congrArg (fun t => t * m * (1+E-F)) h₁
    linarith only [hw,hz,arm_eq hm c,congrArg (fun t => E*t) (arm_eq hm b),
      congrArg (fun t => F*t) (arm_eq hm d)]
  exact h.trans_eq (by field_simp)

lemma numerator_third {m b c d E F D : ℝ} (hm : 0 < m)
    (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) (hs : b+c+d = 0)
    (he : 0 ≤ E) (he' : E ≤ 0.275) (hf : 0 ≤ F) (hf' : F ≤ 0.275)
    (hD : 0.65 + 0.18*massAt m b ≤ D) :
    -((b+E*c+F*d)/D) ≤ massAt m b*(2*m/0.83) := by
  obtain ⟨ha,hβ,hγ,h₁⟩ := mass_constraints hm hb hc hd hs
  have ha' : massAt m b ≤ 1 := by linarith
  rw [← neg_div,div_le_iff₀ (by linarith : 0 < D)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
  have h : -(b+E*c+F*d) ≤ (2*massAt m b - 0.45*(1-massAt m b))*m := by
    have h₂ := mul_le_mul_of_nonneg_left (show 2*E-F-1 ≤ -0.45 by linarith) (mul_nonneg hβ hm.le)
    have h₃ := mul_le_mul_of_nonneg_left (show 2*F-E-1 ≤ -0.45 by linarith) (mul_nonneg hγ hm.le)
    have h₄ := mul_le_mul_of_nonneg_left (show 2-E-F ≤ 2 by linarith) (mul_nonneg ha hm.le)
    have hz := congrArg (fun t => t * m * (1+E+F)) h₁
    linarith only [h₂,h₃,h₄,hz,congrArg (fun t => t*m) h₁,arm_eq hm b,
      congrArg (fun t => E*t) (arm_eq hm c),congrArg (fun t => F*t) (arm_eq hm d)]
  apply h.trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by norm_num)]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha') hm.le)
    (show 0 ≤ 0.45*0.83 - 0.36*massAt m b by linarith)]

end PachSelection.Orthant
