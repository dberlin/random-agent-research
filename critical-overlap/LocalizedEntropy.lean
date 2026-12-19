module
public import PeakWindow
public import EdgeVisits
public import NearEntropy
public import EntropyTransfer
public import LocalizationScale

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Finset Filter
open scoped Topology Classical

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

def exceptional (n : ℕ) (x : Fin n → α) : ℝ :=
  if p.apart n (localRadius n) (localHeight n) x then 1 else 0

theorem exceptional_tendsto : Tendsto (fun n => p.avg n (p.exceptional n)) atTop (𝓝 0) := by
  obtain ⟨A,_,ha⟩ := p.peakGap_edge
  obtain ⟨B,_,hb⟩ := p.apart_bound
  have h := (localization_edge_tendsto.const_mul A).add (localization_separated_tendsto.const_mul B)
  rw [mul_zero,mul_zero,add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · refine Eventually.of_forall fun n => ?_
    rw [← p.avg_const n 0]
    apply avg_mono
    intro x
    unfold exceptional
    split <;> norm_num
  · refine Eventually.of_forall fun n => ?_
    dsimp only
    refine (hb n (localRadius n) (localMargin n) (localHeight n) (localHeight_nonneg n)).trans
      (add_le_add ?_ le_rfl)
    rw [← mul_div_assoc, ← mul_assoc]
    refine le_trans (le_of_eq ?_) (ha n _ (localMargin_le n) _ (localHeight_nonneg n))
    congr 1
    funext x
    unfold edge
    split_ifs <;> rfl
end Walk

namespace CriticalSource
variable (s : CriticalSource) {n : ℕ}

private lemma ordered_coarse (m : Mask n) (x : Bits n) :
    orderedBound (s.law n) m x ≤ peak (s.law n) m x + logLength n := by
  let p := s.law n
  have hm (i : Time n) := (lowLoad_le p m x i).trans
    ((mul_le_of_le_one_right (exp_pos _).le (belowProb_le_one p m i _)).trans
      (exp_le_exp.mpr (score_le_peak p m x i)))
  have h := sum_le_sum (s := univ) fun i _ => hm i
  simp only [sum_const, card_univ, Time, Fintype.card_fin, Nat.cast_succ, nsmul_eq_mul] at h
  refine (log_le_log (sum_pos (fun t _ => lowLoad_pos p m x t) univ_nonempty) h).trans_eq ?_
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, add_comm]
  rfl

private lemma ordered_local (ha : 1/2 ≤ s.a) (m : Mask n) (x : Bits n) :
    orderedBound (s.law n) m x ≤ peak (s.law n) m x +
      log (s.proxy (localHeight n) (localHeight n + localRadius n * |log (1-s.a)|)
        (2*localRadius n+1) m x) + localHeight n * s.walk.exceptional n (letters n m x) := by
  let D := localRadius n
  let h := localHeight n
  let b := tau (s.law n) m x
  unfold Walk.exceptional
  split
  · have hv : 0 ≤ belowProb (s.law n) m b (h + D*|log (1-s.a)|) :=
      sum_nonneg fun y _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl]
    have hp := log_le_log (show 0 < (n+1:ℝ) * exp (-h) by positivity)
      (le_add_of_nonneg_left (mul_nonneg (by positivity : (0:ℝ) ≤ 2*D+1) hv))
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hp
    apply (s.ordered_coarse m x).trans
    rw [mul_one, add_assoc]
    rw [← sub_eq_add_neg] at hp
    exact add_le_add le_rfl (sub_le_iff_le_add.mp hp)
  · next hgood =>
    rw [mul_zero,add_zero]
    apply s.orderedBound_near ha m x h D
    intro t ht
    have ht' : s.walk.peakGap n t (letters n m x) ≤ h := (s.peakGap_letters n m x t).trans_le ht
    have hb : s.walk.peakGap n b (letters n m x) ≤ h := by
      rw [peakGap_letters, show score (s.law n) m x b = peak (s.law n) m x from rfl, sub_self]
      exact localHeight_nonneg n
    exact ⟨le_of_not_gt fun e => hgood ⟨b,t,e.le,hb,ht'⟩,le_of_not_gt fun e => hgood ⟨t,b,e.le,ht',hb⟩⟩

/-- At the logarithmic scale the first-record converse is attainable, without
any assumption about the existence or value of the mask entropy rate. -/
theorem entropy_excess (ha : 1/2 ≤ s.a) :
    Tendsto (fun n => (bestKL (s.law n) (s.mask n) - correctedPeak (s.law n) (s.mask n)) /
      logLength n) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := s.entropy_transfer
  have hu := (localization_entropy_tendsto hC (abs_nonneg (log (1-s.a)))).add
    (s.walk.exceptional_tendsto.const_mul 2)
  rw [mul_zero,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun n => div_nonneg (sub_nonneg.mpr
      (entropy_optimum (s.law n) (s.mask n) (s.mask_nonneg n) (s.mask_sum n)).2.1) (logLength_nonneg n)
  · filter_upwards [logLength_tendsto.eventually_gt_atTop 0] with n hn
    have hh := localHeight_nonneg n
    have h := hc n (localHeight n) (localHeight n + localRadius n * |log (1-s.a)|)
      (2*localRadius n+1) (by positivity) (by positivity) _ (s.ordered_local ha)
    refine (div_le_div_of_nonneg_right h hn.le).trans_eq ?_
    rw [add_div, s.average_letters n (fun z => localHeight n * s.walk.exceptional n z), Walk.avg_mul]
    congr 1
    unfold localHeight
    field_simp

/-- Only the rate of the surviving mask is needed; the causal encoder and its
logarithmic error are no longer hypotheses. -/
theorem entropy_of_mask_rate (ha : 1/2 ≤ s.a) {r : ℝ}
    (hr : Tendsto (fun n => s.maskCost n / logLength n) atTop (𝓝 r)) :
    Tendsto (fun n => (peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n)) /
      logLength n) atTop (𝓝 (1/2-r)) := by
  have h := (s.corrected_rate hr).sub (s.entropy_excess ha)
  simpa only [← sub_div, sub_sub_sub_cancel_right, sub_zero] using h

end CriticalSource
end
end CriticalOverlap
