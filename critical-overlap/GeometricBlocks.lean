module
public import StripScale

@[expose] public section
namespace CriticalOverlap
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped NNReal Topology Classical

/-- Pack disjoint blocks of log-width `u` between `l^6` and `(n+1)/l`,
where `l = logLength n`. The two margins cost only `7 * log l` in log-time. -/
theorem geometric_blocks {u : ℝ} (hu : 0 < u) (σ : ℝ) (hσ : 0 < σ) :
    ∃ (k : ℕ → ℕ) (s : ∀ n, Fin (k n) → ℝ≥0),
      Tendsto (fun n => (k n : ℝ) / logLength n) atTop (𝓝 (1/u)) ∧
      (∀ n i, 0 < s n i) ∧
      (∀ n i j, i < j → (s n i : ℝ) * exp u ≤ (s n j : ℝ)) ∧
      (∀ C : ℝ, 0 < C → ∀ᶠ n in atTop, ∀ i,
        (logLength n ^ 2 / σ) / √(s n i : ℝ) < C ∧ (s n i : ℝ) * exp u < C*(n : ℝ)) := by
  let x (n : ℕ) := (logLength n - 7 * log (logLength n)) / u
  have hx : Tendsto (fun n => x n / logLength n) atTop (𝓝 (1/u)) := by
    have h := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logLength_tendsto).const_mul 7
    have ht := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h).div_const u
    rw [mul_zero, sub_zero] at ht
    apply ht.congr'
    filter_upwards [logLength_tendsto.eventually_gt_atTop 0] with n hl
    change (1 - 7 * (log (logLength n) / logLength n)) / u = x n / logLength n
    unfold x
    rw [div_right_comm (logLength n - _), sub_div (logLength n), div_self hl.ne', mul_div_assoc]
  have htop := logLength_tendsto.num (by positivity) hx
  let k (n : ℕ) := ⌊x n⌋₊
  let s (n : ℕ) (i : Fin (k n)) : ℝ≥0 :=
    ⟨exp (6 * log (logLength n) + (i.val : ℝ) * u), (exp_pos _).le⟩
  refine ⟨k, s, ?_, fun _ _ => exp_pos _, ?_, ?_⟩
  · have ht := (tendsto_nat_floor_div_atTop.comp htop).mul hx
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards [htop.eventually_gt_atTop 0] with n hn
    exact div_mul_div_cancel₀ hn.ne'
  · intro n i j hij
    have h : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
    change exp _ * exp u ≤ exp _
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right h hu.le]
  intro C hC
  filter_upwards [htop.eventually_ge_atTop 0, logLength_tendsto.eventually_gt_atTop 0,
    logLength_tendsto.eventually_gt_atTop (1 / (C*σ)),
    logLength_tendsto.eventually_gt_atTop (2 / C), eventually_ge_atTop 1] with n hx0 hl h₁ h₂ hn
  intro i
  let l := logLength n
  have hl0 : 0 < l := hl
  constructor
  · have hs : l^3 ≤ √(s n i : ℝ) := by
      apply le_sqrt_of_sq_le
      calc (l^3)^2 = exp (6 * log l) := by
             simpa [exp_log hl0, ← pow_mul] using (exp_nat_mul (log l) 6).symm
           _ ≤ exp (6 * log l + (i.val : ℝ) * u) := exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))
    rw [div_lt_iff₀ (lt_of_lt_of_le (by positivity) hs), div_lt_iff₀ hσ]
    calc l^2 < C * l^3 * σ := by
           linarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity : 0 < C*σ)).mp h₁)
             (by positivity : 0 < l^2)]
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC.le) hσ.le
  · have hi : (i.val : ℝ) + 1 ≤ (k n : ℝ) := by exact_mod_cast i.isLt
    have hwidth : ((i.val : ℝ) + 1) * u ≤ l - 7 * log l :=
      (le_div_iff₀ hu).mp (hi.trans (Nat.floor_le hx0))
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (s n i : ℝ) * exp u ≤ exp (l - log l) := by
           change exp (6 * log l + (i.val : ℝ) * u) * exp u ≤ _
           rw [← exp_add, exp_le_exp]
           linarith only [hwidth]
         _ = ((n : ℝ) + 1) / l := by
           rw [exp_sub, exp_log hl0, show exp l = (n : ℝ) + 1 from exp_log (by positivity)]
         _ < C * n := by
           rw [div_lt_iff₀ hl0]
           linarith only [hn1, mul_lt_mul_of_pos_right ((div_lt_iff₀ hC).mp h₂)
             (zero_lt_one.trans_le hn1)]

end
end CriticalOverlap
