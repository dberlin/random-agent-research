module
public import WindowTail

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Filter Real
open scoped Topology

/-- The moving barrier is smaller than the diffusive scale. -/
lemma log_sq_div_sqrt : Tendsto (fun n : ℕ => logLength n ^ 2 / √(n:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hu := ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 4 one_ne_zero).comp ht).sqrt
  rw [sqrt_zero] at hu
  refine hu.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, one_mul, add_neg_cancel_right, logLength]
  rw [sqrt_div (by positivity), show log ((n:ℝ)+1)^4 = (log ((n:ℝ)+1)^2)^2 by ring,
    sqrt_sq (sq_nonneg _)]

/-- The constant multiplying `log(n+1)` in the coupling error can depend
on the step law. The probability of exceeding it is then quadratic in `1/n`. -/
lemma coupling_tail {lam K : ℝ} (hl : 0 < lam) (hk : 1 ≤ K) (A n : ℕ) :
    K * (n:ℝ)^A / exp (lam * (((A:ℝ)+2)/lam * logLength n)) ≤ K / (n+1:ℝ)^2 := by
  have he : lam * (((A:ℝ)+2)/lam * logLength n) = ((A:ℝ)+2)*logLength n := by
    field_simp
  rw [he, add_mul, exp_add, exp_nat_mul, two_mul, exp_add, logLength,
    exp_log (by positivity), ← sq]
  have hp : 0 < K := zero_lt_one.trans_le hk
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) A) hp.le) (by positivity)

lemma interpolation_tail {n : ℕ} (hn : 6 ≤ logLength n) :
    (n+1:ℝ) * (4 * exp (-(logLength n)^2/2)) ≤ 4 / (n+1:ℝ)^2 := by
  have he : -(logLength n)^2 / 2 ≤ -(3 * logLength n) := by nlinarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr he) (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ (n+1:ℝ)))
  rw [exp_neg, show (3:ℝ)*logLength n = ((3:ℕ):ℝ) * logLength n by norm_num, exp_nat_mul,
    logLength, exp_log (by positivity)]
  apply le_of_eq
  field_simp

lemma scaled_error {C : ℝ} (hc : 0 ≤ C) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 * (C / (n+1:ℝ)^2)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (logLength_tendsto.const_div_atTop C)
  · exact Eventually.of_forall fun _ => by positivity
  · filter_upwards [logLength_tendsto.eventually_ge_atTop 1] with n hn
    have hl := zero_lt_one.trans_le hn
    have hs : √(n:ℝ) ≤ (n+1:ℝ)^2 := by
      refine le_trans (b := (n:ℝ)+1) ?_ (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      rw [sqrt_le_left (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs (sq_nonneg _))
      (by positivity : 0 ≤ C / (n+1:ℝ)^2)).trans ?_
    rw [div_mul_div_comm, mul_comm _ C, mul_div_mul_right _ _ (by positivity)]
    exact div_le_div_of_nonneg_left hc hl (by nlinarith)

/-- Changing the barrier by any fixed multiple of `log(n+1)` does not
change the leading constant, for a distribution with the given right slope. -/
theorem shifted_limit {F : ℝ → ℝ} {c σ : ℝ} (hσ : 0 < σ)
    (hF : Tendsto (fun x => F x / x) (𝓝[>] 0) (𝓝 c)) (d : ℝ) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n ^ 2 *
      F ((logLength n ^ 2 / σ + d * logLength n) / √(n:ℝ))) atTop (𝓝 (c/σ)) := by
  let g (n : ℕ) := 1/σ + d / logLength n
  let y (n : ℕ) := (logLength n ^ 2 / σ + d * logLength n) / √(n:ℝ)
  have hg : Tendsto g atTop (𝓝 (1/σ)) := by
    simpa only [add_zero] using (logLength_tendsto.const_div_atTop d).const_add (1/σ)
  have he : ∀ᶠ n in atTop, logLength n ^ 2 / √(n:ℝ) * g n = y n := by
    filter_upwards [logLength_tendsto.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hl hn
    unfold g y
    field_simp
  have hy : Tendsto y atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h := log_sq_div_sqrt.mul hg
      rw [zero_mul] at h
      exact h.congr' he
    · filter_upwards [he,hg.eventually_const_lt (by positivity : 0 < 1/σ),
        eventually_gt_atTop 0,logLength_tendsto.eventually_gt_atTop 0] with n he' hp hn hl
      change 0 < y n
      rw [← he']
      positivity
  have h := (hF.comp hy).mul hg
  rw [← mul_div_assoc, mul_one] at h
  refine h.congr' ?_
  filter_upwards [he,hg.eventually_const_lt (by positivity : 0 < 1/σ),
    eventually_gt_atTop 0,logLength_tendsto.eventually_gt_atTop 0] with n he' hp hn hl
  change F (y n) / y n * g n = _ * F (y n)
  rw [← he']
  field_simp

end
end CriticalOverlap
