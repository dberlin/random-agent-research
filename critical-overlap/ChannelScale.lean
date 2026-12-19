module
public import SharpSurvival

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Filter Real
open scoped Topology

/-- Passing from a thin-shell estimate to the cost estimate loses one
logarithm, precisely the normalization of the entropy rate. -/
lemma channel_scale (e q : ℕ → ℝ)
    (hq : Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 * q n) atTop (𝓝 0))
    (he : ∀ᶠ n : ℕ in atTop, |e n| ≤ (1 + logLength n) * q n + 2 * exp (-logLength n)) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 * e n / logLength n) atTop (𝓝 0) := by
  have ht := (((logLength_tendsto.const_div_atTop 1).add_const 1).mul hq).add
    (logLength_tendsto.const_div_atTop 2)
  rw [mul_zero,add_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he,logLength_tendsto.eventually_ge_atTop 1] with n hn hl
  let l := logLength n
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hroot : √(n:ℝ) / l^2 * exp (-l) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _),
      show exp l = (n:ℝ)+1 from exp_log (by positivity)]
    exact (div_le_self (sqrt_nonneg _) (one_le_pow₀ hl)).trans ((sqrt_le_left (by positivity)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (logLength_nonneg n),
    abs_of_nonneg (by positivity : 0 ≤ √(n:ℝ) / logLength n ^ 2)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ √(n:ℝ) / logLength n ^ 2)) hl0.le).trans ?_
  rw [mul_add,add_div]
  apply add_le_add
  · change √(n:ℝ)/l^2 * ((1+l)*q n) / l ≤ (1/l+1)*(√(n:ℝ)/l^2*q n)
    apply le_of_eq
    field_simp
  · apply div_le_div_of_nonneg_right _ hl0.le
    change √(n:ℝ)/l^2 * (2*exp (-l)) ≤ 2
    linarith only [hroot]

end
end CriticalOverlap
