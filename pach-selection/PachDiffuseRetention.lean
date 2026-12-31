module

public import PachRetentionLoss

@[expose] public section
noncomputable section
namespace PachSelection
open Filter Real Topology

/-- Theorem 2‴ with the deletion-volume assumption removed by the sharp
form of Theorem 2. The same retained fraction works for all dimensions
past one threshold, all lists of bases, arbitrary finite affine lists,
and all Borel laws, even without the spherical density assumption. -/
theorem theorem2_triple_prime : ∃ L : ℕ → ℝ, (∀ k, 0 ≤ L k) ∧
    Tendsto (fun k : ℕ => L k/((k:ℝ)+1)) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => √(k:ℝ)*retainedFraction L k^(1/(k:ℝ)))
      atTop (𝓝 (√(exp 1/(2*π)))) ∧
    ∀ᶠ k : ℕ in atTop, WeightedRays k (retainedFraction L k) ∧
      WeightedGuarantees k (retainedFraction L k) ∧ MeasureGuarantees k (retainedFraction L k) := by
  obtain ⟨L,hL,hlim,hret⟩ := common_retention_loss
  refine ⟨L,hL,hlim,?_,hret⟩
  apply normalized_log_to_root (by positivity) (Eventually.of_forall (retainedFraction_pos L))
  rw [log_sqrt (by positivity),log_div (by positivity) (by positivity),log_exp]
  exact retention_log_limit hlim

/-- The main term in the polynomial-remainder comparison is already
smaller than any such subexponentially penalized fraction. -/
lemma polynomial_target_lt {L : ℕ → ℝ}
    (h : Tendsto (fun k : ℕ => L k/((k:ℝ)+1)) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, (2*π*(k:ℝ))^(-(k:ℝ)/2) < retainedFraction L k := by
  have hlim := (retention_log_limit h).eventually
    (lt_mem_nhds (show -(log (2*π))/2 < (1-log (2*π))/2 by linarith))
  filter_upwards [hlim,eventually_gt_atTop 0] with k h₁ hk
  have hp : (0:ℝ) < k := by positivity
  rw [← log_lt_log_iff (by positivity) (retainedFraction_pos L k),log_rpow (by positivity),
    log_mul (by positivity) hp.ne']
  change -(log (2*π))/2 < log k/2 + log (retainedFraction L k)/k at h₁
  have h₂ : -(log (2*π))/2-log k/2 < log (retainedFraction L k)/k := by linarith only [h₁]
  rw [lt_div_iff₀ hp] at h₂
  linarith only [h₂]

/-- In particular, the numerical polynomial remainder for the finite
selection constant holds with power loss zero. -/
theorem selectionConstant_polynomial_remainder :
    ∀ᶠ k : ℕ in atTop, (2*π*(k:ℝ))^(-(k:ℝ)/2) < selectionConstant k := by
  obtain ⟨L,_,hlim,hret⟩ := common_retention_loss
  filter_upwards [polynomial_target_lt hlim,hret] with k hk h
  exact hk.trans_le h.2.1.guarantees.le_selectionConstant

end PachSelection
