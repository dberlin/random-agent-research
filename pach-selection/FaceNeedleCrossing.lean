module

public import FaceNeedleRatio

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Needle
open MeasureTheory Filter Real

/-- On the positive half of a reflected needle, all three rearrangements
reduce to comparison with a multiple of a function of known integral. -/
lemma centered_crossing {μ : Measure ℝ} {g w : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hs : ∀ᵐ x ∂μ, 0 < x) (hc : ∀ᵐ x ∂μ, (x-a)*w x ≥ 0)
    (hm : ∀ {x y : ℝ}, 0 < x → x ≤ y → g x/x ≤ g y/y)
    (hi : Integrable (fun x => x*w x) μ) (h₀ : ∫ x, x*w x ∂μ = 0)
    (hj : Integrable (fun x => g x*w x) μ) : 0 ≤ ∫ x, g x*w x ∂μ := by
  have he : (fun x => (g a/a)*(x*w x)) ≤ᵐ[μ] fun x => g x*w x := by
    filter_upwards [hs,hc] with x hx hw
    rw [← mul_assoc]
    rcases lt_trichotomy x a with h|h|h
    · have hw' : w x ≤ 0 := by
        by_contra! hp
        exact (mul_neg_of_neg_of_pos (sub_neg.mpr h) hp).not_ge hw
      exact mul_le_mul_of_nonpos_right ((div_le_iff₀ hx).mp (hm hx h.le)) hw'
    · rw [h,div_mul_cancel₀ _ ha.ne']
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mp (hm ha h.le))
      (nonneg_of_mul_nonneg_right hw (sub_pos.mpr h))
  have h := integral_mono_ae (hi.const_mul (g a/a)) hj he
  rwa [integral_const_mul,h₀,mul_zero] at h

lemma skew_scaled {u x y : ℝ} (hl : 0 ≤ u) (hx : 0 < x) (hxy : x ≤ y) :
    skew (u*y)/y ≤ skew (u*x)/x := by
  rcases hl.eq_or_lt with h|h
  · simp [← h,skew_zero]
  have hy := hx.trans_le hxy
  have hs := skew_ratio (mul_pos h hx) (mul_le_mul_of_nonneg_left hxy h.le)
  rw [div_le_div_iff₀ (mul_pos h hy) (mul_pos h hx)] at hs
  rw [div_le_div_iff₀ hy hx]
  apply le_of_mul_le_mul_left _ h
  linarith only [hs]

lemma cubic_scaled {u x y : ℝ} (hl : 0 ≤ u) (hx : 0 < x) (hxy : x ≤ y) :
    cubicError (u*x)/x ≤ cubicError (u*y)/y := by
  rcases hl.eq_or_lt with h|h
  · simp [← h,cubic_zero]
  have hy := hx.trans_le hxy
  have hs := cubic_ratio (mul_pos h hx) (mul_le_mul_of_nonneg_left hxy h.le)
  rw [div_le_div_iff₀ (mul_pos h hx) (mul_pos h hy)] at hs
  rw [div_le_div_iff₀ hx hy]
  apply le_of_mul_le_mul_left _ h
  linarith only [hs]

lemma cubic_loss {μ : Measure ℝ} {w : ℝ → ℝ} {a u : ℝ} (ha : 0 < a) (hl : 0 ≤ u)
    (hs : ∀ᵐ x ∂μ, 0 < x) (hc : ∀ᵐ x ∂μ, (x-a)*w x ≥ 0)
    (hi : Integrable (fun x => x*w x) μ) (h₀ : ∫ x, x*w x ∂μ = 0)
    (hj : Integrable (fun x => skew (u*x)*w x) μ) (hk : Integrable (fun x => x^3*w x) μ) :
    -(∫ x, skew (u*x)*w x ∂μ) ≤ 4*u^3/(3*π)*(∫ x, x^3*w x ∂μ) := by
  let c := 4*u^3/(3*π)
  let e := 2*u/π
  have he : (fun x => cubicError (u*x)*w x) = fun x =>
      (c*(x^3*w x)+skew (u*x)*w x)-e*(x*w x) := by
    funext x; unfold cubicError c e; ring
  have hJ : Integrable (fun x => cubicError (u*x)*w x) μ := by
    rw [he]; exact ((hk.const_mul c).add hj).sub (hi.const_mul e)
  have h := centered_crossing (g := fun x => cubicError (u*x)) ha hs hc (fun hx hxy => cubic_scaled hl hx hxy)
    hi h₀ hJ
  have hab : Integrable (fun x => c*(x^3*w x)+skew (u*x)*w x) μ := (hk.const_mul c).add hj
  rw [he,integral_sub hab (hi.const_mul e),integral_add (hk.const_mul c) hj,
    integral_const_mul,integral_const_mul,h₀,mul_zero,sub_zero] at h
  change -(∫ x, skew (u*x)*w x ∂μ) ≤ c*(∫ x, x^3*w x ∂μ)
  linarith only [h]

end PachSelection.Orthant.Needle
