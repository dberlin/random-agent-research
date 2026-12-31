module

public import PachStarRate
public import PachBorel

@[expose] public section
noncomputable section
namespace PachSelection
open Filter Real Topology

/-- The shifted factorial–ball normalization of Theorem 2‴. -/
def retainedFraction (L : ℕ → ℝ) (k : ℕ) := exp (-(L k)) / ((k.factorial:ℝ)*ballKappa (k+1))

lemma retainedFraction_pos (L : ℕ → ℝ) (k : ℕ) : 0 < retainedFraction L k := by
  have h := ballKappa_pos (Nat.succ_pos k)
  unfold retainedFraction
  positivity

lemma WeightedRays.mono {k : ℕ} {a b : ℝ} (h : WeightedRays k a) (hle : b ≤ a) :
    WeightedRays k b := by
  intro η _ _ P hp hs V hV
  obtain ⟨T,hT,hr⟩ := h η P hp hs V hV
  exact ⟨T,fun i => hle.trans (hT i),hr⟩

/-- A single nonnegative loss, uniform in all input lists and laws, works
for the finite and Borel versions at once. The limit is taken in the
actual number of colors `d=k+1`, as in the deletion hypothesis. -/
theorem common_retention_loss : ∃ L : ℕ → ℝ, (∀ k, 0 ≤ L k) ∧
    Tendsto (fun k : ℕ => L k/((k:ℝ)+1)) atTop (𝓝 0) ∧
    ∀ᶠ k : ℕ in atTop, WeightedRays k (retainedFraction L k) ∧
      WeightedGuarantees k (retainedFraction L k) ∧ MeasureGuarantees k (retainedFraction L k) := by
  obtain ⟨A,hA,h⟩ := eventually_weighted_rays
  let ν : ℝ := 1/16000000000
  let L (k : ℕ) := A*((k:ℝ)+1)^(1-ν)
  refine ⟨L,fun k => by unfold L; positivity,?_,?_⟩
  · have hν : 0 < ν := by unfold ν; norm_num
    have ht := ((tendsto_rpow_neg_atTop hν).comp succ_cast_top).const_mul A
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards with k
    change A*((k:ℝ)+1)^(-ν) = L k / _
    unfold L
    rw [mul_div_assoc,← rpow_sub_one (by positivity : ((k:ℝ)+1) ≠ 0),
      show 1-ν-1 = -ν by ring]
  · filter_upwards [h] with k hk
    have hr : WeightedRays k (retainedFraction L k) := hk
    have hw := hr.weighted (retainedFraction_pos L k)
    exact ⟨hr,hw,hw.measures (retainedFraction_pos L k)⟩

lemma loss_per_coordinate {L : ℕ → ℝ}
    (h : Tendsto (fun k : ℕ => L k/((k:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => L k/k) atTop (𝓝 0) := by
  have ht := h.mul succ_div_self
  rw [zero_mul] at ht
  apply ht.congr'
  filter_upwards with k
  exact div_mul_div_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)

lemma retention_log_limit {L : ℕ → ℝ}
    (h : Tendsto (fun k : ℕ => L k/((k:ℝ)+1)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => log k/2 + log (retainedFraction L k)/k)
      atTop (𝓝 ((1-log (2*π))/2)) := by
  have ht := shifted_baseLog_limit.sub (loss_per_coordinate h)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards with k
  have hp := ballKappa_pos (Nat.succ_pos k)
  rw [retainedFraction,log_div (by positivity) (by positivity),log_exp]
  ring

end PachSelection
