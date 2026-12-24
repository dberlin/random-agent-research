module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace GeodesicConsensus
open Real Set
noncomputable section

private lemma increasing_from_zero {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 a))
    (hd : ∀ x ∈ Ioo 0 a, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) {u : ℝ} (hu : u ∈ Icc 0 a) :
    f 0 ≤ f u := by
  have inc : MonotoneOn f (Icc 0 a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,h,_⟩ := hd x hx
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨_,h,hle⟩ := hd x hx
      rwa [h.deriv]
  exact inc ⟨le_rfl,ha.le⟩ hu hu.1

/-- The negative power at the midpoint is at most the average at the ends. -/
private lemma neg_mid {a x u : ℝ} (hx : x ∈ Ioo 0 a) (hu : u ≤ 0) :
    2*a^u ≤ (a+x)^u + (a-x)^u := by
  have ha := hx.1.trans hx.2
  have h₁ : 0 < a+x := by linarith [hx.1]
  have h₂ : 0 < a-x := by linarith [hx.2]
  have prod := rpow_le_rpow_of_nonpos (mul_pos h₁ h₂)
    (show (a+x)*(a-x) ≤ a*a by nlinarith [sq_nonneg x]) hu
  rw [mul_rpow ha.le ha.le,mul_rpow h₁.le h₂.le] at prod
  have sum : 0 ≤ (a+x)^u+(a-x)^u := by positivity
  nlinarith [sq_nonneg ((a+x)^u-(a-x)^u)]

private lemma power_slope {a s b : ℝ} (ha : 0 < a) (hs : s ∈ Ioc 1 2) (hb : b ∈ Icc 0 a) :
    2*(s-1)*b*a^(s-2) ≤ (a+b)^(s-1) - (a-b)^(s-1) := by
  have pos : 0 < s-1 := sub_pos.mpr hs.1
  let f := fun x : ℝ => (a+x)^(s-1) - (a-x)^(s-1) - 2*(s-1)*x*a^(s-2)
  have hc : ContinuousOn f (Icc 0 a) := by
    unfold f; fun_prop (disch := positivity)
  have inc : f 0 ≤ f b := by
    apply increasing_from_zero ha hc _ hb
    intro x hx
    have h₁ : 0 < a+x := by linarith [hx.1]
    have h₂ : 0 < a-x := by linarith [hx.2]
    have h := hasDerivAt_id' x
    have plus := (h.const_add a).rpow_const (p := s-1) (Or.inl h₁.ne')
    have minus := (h.const_sub a).rpow_const (p := s-1) (Or.inl h₂.ne')
    refine ⟨_,(plus.sub minus).sub ((h.const_mul (2*(s-1))).mul_const (a^(s-2))),?_⟩
    rw [show s-1-1=s-2 by ring]
    nlinarith only [mul_le_mul_of_nonneg_left (neg_mid hx (sub_nonpos.mpr hs.2)) pos.le]
  simpa [f,sub_nonneg] using inc

/-- A two-point estimate on nonnegative scalars, including a zero endpoint. -/
lemma power_mean {a s b : ℝ} (ha : 0 < a) (hs : s ∈ Ioc 1 2) (hb : b ∈ Icc 0 a) :
    (a^2 + (s-1)*b^2)^(s/2) ≤ ((a+b)^s + (a-b)^s)/2 := by
  have pos : 0 < s-1 := sub_pos.mpr hs.1
  have sp : 0 < s := by linarith
  let f := fun x : ℝ => (a+x)^s + (a-x)^s - 2*(a^2+(s-1)*x^2)^(s/2)
  have hc : ContinuousOn f (Icc 0 a) := by
    unfold f; fun_prop (disch := positivity)
  have inc : f 0 ≤ f b := by
    apply increasing_from_zero ha hc _ hb
    intro x hx
    have h₁ : 0 < a+x := by linarith [hx.1]
    have h₂ : 0 < a-x := by linarith [hx.2]
    have h := hasDerivAt_id' x
    have plus := (h.const_add a).rpow_const (p := s) (Or.inl h₁.ne')
    have minus := (h.const_sub a).rpow_const (p := s) (Or.inl h₂.ne')
    have arg := ((h.pow 2).const_mul (s-1)).const_add (a^2)
    have da := arg.rpow_const (p := s/2) (Or.inl (by dsimp; positivity))
    refine ⟨_,(plus.add minus).sub (da.const_mul 2),?_⟩
    have factor := rpow_le_rpow_of_nonpos (sq_pos_of_pos ha)
      (le_add_of_nonneg_right (show 0 ≤ (s-1)*x^2 by positivity)) (show s/2-1 ≤ 0 by linarith [hs.2])
    rw [← Real.rpow_natCast_mul ha.le,show (↑(2:ℕ):ℝ)*(s/2-1)=s-2 by norm_num; ring] at factor
    have hx0 := hx.1
    have slope := power_slope ha hs (Ioo_subset_Icc_self hx)
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left slope sp.le,
      mul_le_mul_of_nonneg_left factor (show 0 ≤ 2*s*(s-1)*x by positivity)]
  simp only [f,add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at inc
  rw [← Real.rpow_natCast_mul ha.le,show (↑(2:ℕ):ℝ)*(s/2)=s by norm_num; ring] at inc
  linarith

/-- One resampling step with rate `2-s`, in the form used for event masses. -/
theorem two_point {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : s ∈ Ioc 1 2) :
    (s*(x^2+y^2) + 2*(2-s)*x*y)/4 ≤ ((x^s+y^s)/2)^(2/s) := by
  wlog le : y ≤ x generalizing x y
  · simpa only [add_comm (y^2),add_comm (y^s),mul_right_comm _ y x] using
      this hy hx (le_of_not_ge le)
  have sp : 0 < s := by linarith [hs.1]
  by_cases h : x = 0
  · have e : y = 0 := by linarith
    simp [h,e,Real.zero_rpow sp.ne',Real.zero_rpow (show 2/s ≠ 0 by positivity)]
  have pos : 0 < (x+y)/2 := by linarith [lt_of_le_of_ne hx (Ne.symm h)]
  have p := power_mean pos hs (show (x-y)/2 ∈ Icc 0 ((x+y)/2) from ⟨by linarith,by linarith⟩)
  rw [show (x+y)/2+(x-y)/2=x by ring,show (x+y)/2-(x-y)/2=y by ring] at p
  have g := sub_pos.mpr hs.1
  have nn : 0 ≤ ((x+y)/2)^2+(s-1)*((x-y)/2)^2 := by positivity
  have q := Real.rpow_le_rpow (Real.rpow_nonneg nn _) p (show 0 ≤ 2/s by positivity)
  rw [← rpow_mul nn,show s/2*(2/s)=1 by field_simp,Real.rpow_one] at q
  exact le_trans (le_of_eq (by ring)) q

/-- Bilinear form on the two pairs of conditional event masses. -/
lemma two_point_cross {a b c d s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : s ∈ Ioc 1 2) :
    (s*(a^(s⁻¹)*c^(s⁻¹)+b^(s⁻¹)*d^(s⁻¹)) +
      (2-s)*(a^(s⁻¹)*d^(s⁻¹)+b^(s⁻¹)*c^(s⁻¹)))/4 ≤
      ((a+b)/2)^(s⁻¹)*((c+d)/2)^(s⁻¹) := by
  have sp : 0 < s := by linarith [hs.1]
  have diag {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
      (s*((u^(s⁻¹))^2+(v^(s⁻¹))^2) + 2*(2-s)*u^(s⁻¹)*v^(s⁻¹))/4 ≤
      (((u+v)/2)^(s⁻¹))^2 := by
    have g := two_point (Real.rpow_nonneg hu (s⁻¹)) (Real.rpow_nonneg hv (s⁻¹)) hs
    rw [rpow_inv_rpow hu sp.ne',rpow_inv_rpow hv sp.ne',
      show 2/s = s⁻¹*(↑(2:ℕ):ℝ) by norm_num; ring,Real.rpow_mul_natCast (by positivity)] at g
    exact g
  let x := a^(s⁻¹)
  let y := b^(s⁻¹)
  let z := c^(s⁻¹)
  let w := d^(s⁻¹)
  have prod := mul_le_mul (diag ha hb) (diag hc hd)
    (by have := sub_nonneg.mpr hs.2; positivity) (sq_nonneg _)
  have det : 0 ≤ (s-1)*(x*w-y*z)^2 := mul_nonneg (sub_nonneg.mpr hs.1.le) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine le_trans ?_ prod
  unfold x y z w at det
  nlinarith only [det]

end
end GeodesicConsensus
