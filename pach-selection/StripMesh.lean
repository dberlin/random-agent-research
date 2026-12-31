module

public import StripRate

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open Real Filter
open scoped Topology

/-- For the paper's `d⁻²` mesh no separate subexponential density
    hypothesis is required: `M=o(d^(3/2))` suffices. -/
theorem inverse_square_mesh {M : ℕ → ℝ}
    (hm : Tendsto (fun d => M d/((d:ℝ)*√(d:ℝ))) atTop (𝓝 0)) :
    ∃ L : ℕ → ℝ, (∀ d, 0 ≤ L d) ∧ Tendsto (fun d => L d/(d:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ d in atTop, DeletionGuarantee d (M d) (1/(d:ℝ)^2) (L d) := by
  have hlog : Tendsto (fun d : ℕ => log d / (d:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine deletion_rate_of_bound (H:=fun d => 2*log d) ?_ ?_ (.of_forall fun _ => by positivity) ?_
  · simpa only [mul_zero,mul_div_assoc] using hlog.const_mul 2
  · filter_upwards [eventually_ge_atTop 1,hm.eventually (gt_mem_nhds zero_lt_one)] with d hd h hM
    have h₂ : (1:ℝ) ≤ d := by exact_mod_cast hd
    have hp : (0:ℝ) < d := zero_lt_one.trans_le h₂
    have ht : M d ≤ (d:ℝ) * √(d:ℝ) := (div_lt_one (by positivity)).mp h |>.le
    have hsq : M d ≤ (d:ℝ)^2 := by
      rw [sq]
      exact ht.trans (mul_le_mul_of_nonneg_left (sqrt_le_self_iff.mpr (.inr h₂)) hp.le)
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log hM hsq
  · apply hm.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hp : (0:ℝ) < d := by positivity
    have h₁ := sqrt_pos.mpr hp
    have he : (d:ℝ) * √(d:ℝ) * √(d:ℝ) = (d:ℝ)^2 := by
      rw [mul_assoc,← sq,sq_sqrt hp.le,sq]
    rw [← he,mul_one_div,mul_div_mul_right _ _ h₁.ne']

end PachSelection.LiftBound
