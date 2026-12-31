module

public import PachDeficitBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Real

/-- Explained variance from conditioning on a pair with covariance `-r`. -/
def explained (r x y : ℝ) := (x^2+y^2+2*r*x*y)/(1-r^2)

lemma explained_triangle {m r w : ℝ} (hm : m ≤ 0.275) (hr : r ≤ m) (hw : 0 ≤ w) (hwr : w ≤ r) :
    explained r w (-w) ≤ 2*m^2 ∧ explained w r (-w) ≤ 2*m^2 ∧ explained (-w) r w ≤ 2*m^2 := by
  have hr₀ := hw.trans hwr
  have h₁ : 0 < 1-r^2 := by nlinarith
  have h₂ : 0 < 1-w^2 := by nlinarith [pow_le_pow_left₀ hw hwr 2]
  have hw₂ := pow_le_pow_left₀ hw hwr 2
  have hr₂ := pow_le_pow_left₀ hr₀ hr 2
  have hv : explained w r (-w) ≤ 2*m^2 := by
    refine le_trans (b := 2*r^2) ?_ (by linarith)
    rw [explained,div_le_iff₀ h₂]
    linarith only [hw₂,mul_nonneg (mul_nonneg hr₀ (sq_nonneg w)) (show 0 ≤ 1-r by linarith)]
  refine ⟨?_,hv,?_⟩
  · refine le_trans (b := 2*w^2) ?_ (by linarith)
    rw [explained,div_le_iff₀ h₁]
    linarith only [mul_nonneg (mul_nonneg hr₀ (sq_nonneg w)) (show 0 ≤ 1-r by linarith)]
  · rwa [show explained (-w) r w = explained w r (-w) by unfold explained; ring]

/-- Secant estimate in the omitted arm. The endpoint `z=-2m` is retained
instead of replacing both endpoints by the worst one. -/
lemma star_secant {x y z m r : ℝ} (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (hs : x+y+z = 0) (hr : r ≤ 1) :
    x^2+y^2+2*r*x*y ≤ (4-2*r)*m^2 + (1-2*r)*m*z := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ z+2*m by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
  have h₃ : x+y = -z := by linarith
  linarith only [h₁,h₂,congrArg (fun x => x^2) h₃,congrArg (fun t => (1-r)*m*t) h₃]

lemma explained_positive {x y z m r : ℝ} (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (hs : x+y+z = 0) (hr : 0 ≤ r) (hr' : r ≤ 0.275) : explained r x y ≤ 5*m^2 := by
  have hm : 0 ≤ m := by linarith
  rw [explained, div_le_iff₀ (by nlinarith : 0 < 1-r^2)]
  linarith only [star_secant hx hy hz hs (show r ≤ 1 by linarith),
    mul_le_mul_of_nonneg_left hz (mul_nonneg (show 0 ≤ 1-2*r by linarith) hm),
    mul_nonneg (mul_nonneg hr (sq_nonneg m)) (show 0 ≤ 4-5*r by linarith)]

lemma explained_negative {x y z m w α : ℝ} (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (hs : x+y+z = 0) (hm : m ≤ 0.275) (hw : 0 ≤ w) (hw' : w ≤ m)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (he : z = m-3*m*α) :
    explained (-w) x y ≤ (1-α)*0.50 + α*0.16 := by
  have hm₀ := hw.trans hw'
  have hw₂ := pow_le_pow_left₀ hw hw' 2
  have hm₂ := pow_le_pow_left₀ hm₀ hm 2
  have hd : 0 < 1-w^2 := by linarith
  have h₁ : (5+4*w)*m^2 ≤ 0.50*(1-w^2) := by
    linarith only [hm₂,hw₂,mul_le_mul_of_nonneg_right (hw'.trans hm) (sq_nonneg m)]
  have h₂ : (2-2*w)*m^2 ≤ 0.16*(1-w^2) := by
    have h₃ : 2*m^2 ≤ 0.16*(1+w) := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 1-w by linarith)]
  have h₄ := star_secant hx hy hz hs (show -w ≤ 1 by linarith)
  rw [he] at h₄
  rw [explained,neg_sq,div_le_iff₀ hd]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ha'),mul_le_mul_of_nonneg_left h₂ ha]

lemma positive_scale {m x y : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.275)
    (hx : x ≤ 2*m^2) (hy : y ≤ 5*m^2) : D₀ m ≤ √((1-x)*(1-y)) := by
  have h := pow_le_pow_left₀ hm hm' 2
  exact sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

lemma negative_scale {m x y α : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.275)
    (hx : x ≤ 2*m^2) (hy : y ≤ (1-α)*0.50 + α*0.16) (ha : 0 ≤ α) (ha' : α ≤ 1) :
    0.65 + 0.18*α ≤ √((1-x)*(1-y)) := by
  have h := pow_le_pow_left₀ hm hm' 2
  apply le_sqrt_of_sq_le
  refine le_trans (b := 0.84875 * (0.5+0.34*α)) ?_ (mul_le_mul (by linarith) (by linarith)
    (by linarith) (by linarith))
  nlinarith

end PachSelection.Orthant
