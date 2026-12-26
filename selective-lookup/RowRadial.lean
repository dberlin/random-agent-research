module

public import Mathlib

@[expose] public section

namespace SelectiveLookup

open Real Finset

private theorem logCosh_deriv (x : ℝ) :
    HasDerivAt (fun y => log (cosh y)) (tanh x) x := by
  rw [tanh_eq_sinh_div_cosh]
  exact (hasDerivAt_cosh x).log (cosh_pos x).ne'

private theorem tanh_deriv (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  rw [show tanh = fun y => sinh y / cosh y from funext tanh_eq_sinh_div_cosh]
  simpa only [← sq, cosh_sq_sub_sinh_sq] using
    (hasDerivAt_sinh x).fun_div (hasDerivAt_cosh x) (cosh_pos x).ne'

/-- Convexity along the segment from zero, with no sign condition on the tilt. -/
theorem logCosh_scale_le (v : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    log (cosh (r * v)) ≤ r * log (cosh v) := by
  have hm : Monotone tanh :=
    monotone_of_hasDerivAt_nonneg (f' := fun x => 1 / cosh x ^ 2) tanh_deriv
      (fun x => div_nonneg zero_le_one (sq_nonneg _))
  have hc : ConvexOn ℝ Set.univ (fun x => log (cosh x)) := by
    apply Monotone.convexOn_univ_of_deriv (fun x => (logCosh_deriv x).differentiableAt)
    rwa [show deriv (fun x => log (cosh x)) = tanh from funext fun x => (logCosh_deriv x).deriv]
  simpa [smul_eq_mul] using hc.2 (Set.mem_univ v) (Set.mem_univ 0) hr (sub_nonneg.mpr hr')
    (add_sub_cancel _ _)

/-- The radial moment bound in the upper estimate of Theorem 5. -/
theorem prod_cosh_scale_le {A : Type*} [Fintype A] (v : A → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (∏ a, cosh (r * v a)) ≤ exp (r * ∑ a, log (cosh (v a))) := by
  rw [mul_sum, Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (cosh_pos _).le) fun a _ =>
    (log_le_iff_le_exp (cosh_pos _)).mp (logCosh_scale_le (v a) hr hr')

private theorem tiltCost_deriv (x : ℝ) :
    HasDerivAt (fun y => y * tanh y - log (cosh y)) (x / cosh x ^ 2) x := by
  simpa only [one_mul, add_sub_cancel_left, ← mul_div_assoc, mul_one] using!
    ((hasDerivAt_id' x).mul (tanh_deriv x)).sub (logCosh_deriv x)

private theorem compareFromZero {f g f' g' : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f 0 = g 0) (h : ∀ x, 0 ≤ x → x ≤ v → f' x ≤ g' x) : f v ≤ g v := by
  have hd (x : ℝ) := (hg x).sub (hf x)
  have hm : MonotoneOn (g - f) (Set.Icc 0 v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 v) (f' := g' - f')
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hx0, hxv⟩ := interior_subset hx
    exact sub_nonneg.mpr (h x hx0 hxv)
  simpa [h0] using hm (Set.left_mem_Icc.mpr hv) (Set.right_mem_Icc.mpr hv) hv

/-- The entropy cost controls the radial curvature at the tilt. -/
theorem tiltCost_curvature_le {v : ℝ} (hv : 0 ≤ v) :
    v ^ 2 / (2 * cosh v ^ 2) ≤ v * tanh v - log (cosh v) := by
  have hd (x : ℝ) : HasDerivAt (fun y => y ^ 2 / (2 * cosh v ^ 2)) (x / cosh v ^ 2) x := by
    have h := ((hasDerivAt_id' x).pow 2).div_const (2 * cosh v ^ 2)
    norm_num at h
    simpa only [mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using! h
  refine compareFromZero hv hd tiltCost_deriv (by simp) ?_
  intro x hx hxv
  have hc : cosh x ≤ cosh v := by rwa [cosh_le_cosh, abs_of_nonneg hx, abs_of_nonneg hv]
  exact div_le_div_of_nonneg_left hx (pow_pos (cosh_pos x) 2)
    (pow_le_pow_left₀ (cosh_pos x).le hc 2)

/-- For nonnegative tilts, the entropy cost is at most half the radial derivative. -/
theorem tiltCost_bounds {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ v * tanh v - log (cosh v) ∧ v * tanh v - log (cosh v) ≤ v * tanh v / 2 := by
  refine ⟨le_trans (by positivity) (tiltCost_curvature_le hv), ?_⟩
  have h : v * tanh v - log (cosh v) ≤ log (cosh v) := by
    refine compareFromZero hv tiltCost_deriv logCosh_deriv (by simp) ?_
    intro x hx _
    rw [tanh_eq_sinh_div_cosh, sq, ← div_div]
    exact div_le_div_of_nonneg_right
      ((div_le_self hx (one_le_cosh x)).trans (self_le_sinh_iff.mpr hx)) (cosh_pos x).le
  linarith

end SelectiveLookup
