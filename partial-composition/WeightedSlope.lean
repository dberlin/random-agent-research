module
public import Polytorus
@[expose] public section
namespace PartialComposition.Spectral
open Complex Metric
noncomputable section
variable {D : ℕ} {f : ℂ → ℂ} {a : ℂ}

private theorem slope_inside (h : Order D f) (b : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 1)
    (z : ℂ) (l : -(1/2) ≤ D * z.re) (u : z.re ≤ 0) : ‖f (exp z)‖ ≤ 2 := by
  obtain ⟨p, e⟩ := h
  have t : ‖p.eval (exp z)‖ ≤ 1 := by
    apply Disk.inside (R := 1) one_pos
    · intro w hw
      rw [e w (norm_ne_zero_iff.mp (hw ▸ one_ne_zero)), norm_mul, norm_pow, hw, one_pow, one_mul]
      exact b w hw
    · rw [norm_exp, Real.exp_le_one_iff]; exact u
  rw [e _ (exp_ne_zero z), norm_mul, norm_pow, norm_exp, ← Real.exp_nat_mul] at t
  have v : 1/2 ≤ Real.exp (D * z.re) := by linarith [Real.add_one_le_exp (D * z.re)]
  linarith [mul_le_mul_of_nonneg_right v (norm_nonneg (f (exp z)))]

/-- A two-sided Laurent order bound controls the slope on the unit circle. -/
theorem weighted_slope (h : Order D f) (k : Order D (fun z => f z⁻¹))
    (b : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 1) (d : HasDerivAt f a 1) : ‖a‖ ≤ 4 * (D : ℝ) := by
  have reg : Differentiable ℂ (f ∘ exp) := by
    obtain ⟨p, e⟩ := h
    have eq : f ∘ exp = (fun z => p.eval (exp z)) / (fun z => exp z ^ D) := by
      funext z
      rw [Function.comp_apply, Pi.div_apply, e _ (exp_ne_zero z), mul_comm,
        mul_div_cancel_right₀ _ (pow_ne_zero _ (exp_ne_zero z))]
    rw [eq]
    exact (p.differentiable.comp differentiable_exp).div (differentiable_exp.pow D)
      (fun z => pow_ne_zero _ (exp_ne_zero z))
  have der : HasDerivAt (f ∘ exp) a 0 := by
    have t : HasDerivAt f a (exp 0) := by rw [exp_zero]; exact d
    simpa only [exp_zero, mul_one] using t.comp 0 (hasDerivAt_exp 0)
  -- Taking a strict upper bound first also covers order zero.
  apply le_of_forall_gt_imp_ge_of_dense
  intro T ht
  have pos : 0 < T := lt_of_le_of_lt (by positivity) ht
  have r : (D : ℝ) * (2/T) ≤ 1/2 := by field_simp; linarith
  have bound (z : ℂ) (hz : z ∈ sphere (0 : ℂ) (2/T)) : ‖(f ∘ exp) z‖ ≤ 2 := by
    rw [mem_sphere, dist_zero_right] at hz
    have s := abs_le.mp ((abs_re_le_norm z).trans hz.le)
    rw [Function.comp_apply]
    rcases le_total z.re 0 with u | u
    · exact slope_inside h b z (by nlinarith [mul_le_mul_of_nonneg_left s.1 (Nat.cast_nonneg (α := ℝ) D)]) u
    · have v := slope_inside k (fun w hw => b _ (by rw [norm_inv, hw, inv_one])) (-z)
        (by rw [neg_re]; nlinarith [mul_le_mul_of_nonneg_left s.2 (Nat.cast_nonneg (α := ℝ) D)])
        (by rw [neg_re]; exact neg_nonpos.mpr u)
      simpa only [exp_neg, inv_inv] using v
  have t := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) reg.diffContOnCl bound
  rw [der.deriv, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at t
  exact t

#check weighted_slope
#print axioms weighted_slope
end
end PartialComposition.Spectral
