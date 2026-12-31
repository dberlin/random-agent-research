module

public import PachDiffuseRetention

@[expose] public section
noncomputable section
namespace PachSelection
open Filter Real Topology

/-- `α₁` with the absolute power `C₀=0`, in dimension `d=k+1`. -/
def alphaOne (k : ℕ) := √(determinantFloor (k+1)) / ((k.factorial:ℝ)*ballKappa (k+1))

lemma alphaOne_pos (k : ℕ) : 0 < alphaOne k := by
  have hp := determinantFloor_pos (Nat.succ_pos k)
  have hb := ballKappa_pos (Nat.succ_pos k)
  unfold alphaOne
  positivity

lemma alphaOne_lt_retained {L : ℕ → ℝ}
    (h : Tendsto (fun k : ℕ => L k/((k:ℝ)+1)) atTop (𝓝 0)) :
    ∀ᶠ k : ℕ in atTop, alphaOne k < retainedFraction L k := by
  have ht := (determinantFloor_log_limit.div_const 2).add (loss_per_coordinate h)
  filter_upwards [ht.eventually (gt_mem_nhds (show (-1:ℝ)/2+0 < 0 by norm_num)),
    eventually_gt_atTop 0] with k hk hk'
  have hp := determinantFloor_pos (Nat.succ_pos k)
  have hb := ballKappa_pos (Nat.succ_pos k)
  have hx : (0:ℝ) < k := by positivity
  change log (determinantFloor (k+1))/k/2 + L k/k < 0 at hk
  rw [alphaOne,retainedFraction,div_lt_div_iff_of_pos_right (by positivity),
    ← log_lt_log_iff (sqrt_pos_of_pos hp) (exp_pos _),log_exp,log_sqrt hp.le]
  field_simp at hk
  linarith only [hk]

/-- Theorem 2″. The exponential saving of the sharp result over `√G₀`
pays the entire polynomial loss. No regularity hypothesis on the row
laws is needed. -/
theorem theorem2_double_prime : ∀ᶠ k : ℕ in atTop, WeightedRays k (alphaOne k) ∧
    WeightedGuarantees k (alphaOne k) ∧ MeasureGuarantees k (alphaOne k) := by
  obtain ⟨L,_,hlim,hret⟩ := common_retention_loss
  filter_upwards [alphaOne_lt_retained hlim,hret] with k h₁ h₂
  have hr := h₂.1.mono h₁.le
  have hw := hr.weighted (alphaOne_pos k)
  exact ⟨hr,hw,hw.measures (alphaOne_pos k)⟩

/-- The zero-power version keeps the normalized exponential base of
Theorem 2′, as asserted in the polynomial-remainder statement. -/
theorem alphaOne_limit : Tendsto (fun k : ℕ => √(k:ℝ)*alphaOne k^(1/(k:ℝ)))
    atTop (𝓝 (1/√(2*π))) := by
  apply normalized_log_to_root (by positivity) (Eventually.of_forall alphaOne_pos)
  have h := shifted_baseLog_limit.add (determinantFloor_log_limit.div_const 2)
  rw [log_div one_ne_zero (by positivity),log_one,log_sqrt (by positivity),
    show 0-log (2*π)/2 = (1-log (2*π))/2 + (-1)/2 by ring]
  apply h.congr'
  filter_upwards with k
  have hp := determinantFloor_pos (Nat.succ_pos k)
  have hb := ballKappa_pos (Nat.succ_pos k)
  rw [alphaOne,log_div (by positivity) (by positivity),log_sqrt hp.le]
  ring

end PachSelection
