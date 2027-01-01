module

public import FaceNeedleBounds

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open Real

def skew (y : ℝ) := (arctan y+y/(1+y^2))/π

def skew' (y : ℝ) := 2/(π*(1+y^2)^2)

def cubicError (y : ℝ) := 4*y^3/(3*π) + skew y - 2*y/π

def cubicError' (y : ℝ) := 4*y^2/π + skew' y - 2/π

lemma skew_zero : skew 0 = 0 := by simp [skew]

lemma skew_odd (y : ℝ) : skew (-y) = -skew y := by rw [skew,skew,arctan_neg,neg_sq]; ring

lemma skew_deriv (y : ℝ) : HasDerivAt skew (skew' y) y := by
  have hp : 0 < 1+y^2 := by positivity
  have hh := ((Real.hasDerivAt_arctan y).add ((hasDerivAt_id' y).div
    (((hasDerivAt_id' y).pow 2).const_add 1) hp.ne')).div_const π
  convert hh using 1
  · rfl
  unfold skew'
  norm_num [Pi.pow_apply]
  field_simp; ring

lemma skew_second (y : ℝ) : HasDerivAt skew' (-8*y/(π*(1+y^2)^3)) y := by
  have h := (((((hasDerivAt_id' y).pow 2).const_add 1).pow 2).const_mul π)
  have hp : 0 < π*(1+y^2)^2 := by positivity
  convert (hasDerivAt_const y (2:ℝ)).div h hp.ne' using 1
  · rfl
  norm_num [Pi.pow_apply]
  field_simp; ring

lemma cubic_zero : cubicError 0 = 0 := by simp [cubicError,skew_zero]

lemma cubic_deriv (y : ℝ) : HasDerivAt cubicError (cubicError' y) y := by
  have h := (((((hasDerivAt_id' y).pow 3).const_mul 4).div_const (3*π)).add
    (skew_deriv y)).sub (((hasDerivAt_id' y).const_mul 2).div_const π)
  convert h using 1
  · rfl
  unfold cubicError'; norm_num; ring

lemma cubic_second (y : ℝ) : HasDerivAt cubicError' (8*y/π*(1-1/(1+y^2)^3)) y := by
  have h := (((((hasDerivAt_id' y).pow 2).const_mul 4).div_const π).add
    (skew_second y)).sub_const (2/π)
  convert h using 1
  · rfl
  norm_num
  field_simp; ring

lemma ratio_monotone {f g h : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, HasDerivAt g (h y) y) (hz : f 0 = 0) (hh : ∀ y, 0 ≤ y → 0 ≤ h y)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : f x/x ≤ f y/y := by
  have ht {z : ℝ} (hz' : 0 ≤ z) : f z ≤ z*g z := by
    have hl : 0*g 0-f 0 ≤ z*g z-f z := by
      apply endpoint_comparison (f := fun r => r*g r-f r) hz'
      intro r hr
      refine ⟨_,?_,((hasDerivAt_id' r).mul (hg r)).sub (hf r)⟩
      linarith only [mul_nonneg hr.1 (hh r hr.1)]
    rw [zero_mul,hz,sub_zero] at hl
    exact sub_nonneg.mp hl
  apply endpoint_comparison (f := fun r => f r/r) hxy
  intro r hr
  have hp := hx.trans_le hr.1
  refine ⟨_,?_,(hf r).div (hasDerivAt_id' r) hp.ne'⟩
  exact div_nonneg (by linarith only [ht hp.le]) (sq_nonneg _)

lemma skew_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : skew y/y ≤ skew x/x := by
  have h := ratio_monotone (f := fun z => -skew z) (g := fun z => -skew' z)
    (h := fun z => -(-8*z/(π*(1+z^2)^3))) (fun z => (skew_deriv z).neg)
    (fun z => (skew_second z).neg) (by simp [skew_zero]) (fun z hz => by
      rw [neg_mul,neg_div,neg_neg]; positivity) hx hxy
  rwa [neg_div,neg_div,neg_le_neg_iff] at h

lemma cubic_ratio {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    cubicError x/x ≤ cubicError y/y := by
  apply ratio_monotone cubic_deriv cubic_second cubic_zero _ hx hxy
  intro z hz
  have he : 1 ≤ (1+z^2)^3 := one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr he))

end PachSelection.Orthant.Needle
