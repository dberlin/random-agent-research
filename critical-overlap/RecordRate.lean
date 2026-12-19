module
public import RecordPrefix
public import RecordSuffix
public import MaskSplit
public import Arcsine

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Finset Real Filter
open scoped Classical Topology

namespace Walk
variable {α : Type} [Fintype α] (p : Walk α)

theorem all_horizons : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    p.survive n 0 * √((n:ℝ)+1) ≤ C := by
  obtain ⟨_,c,_,hc,hl⟩ := p.survival_order
  refine ⟨2*c+1,by positivity,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n; simp [survive,avg,alive,above]; linarith
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hs : √((n:ℝ)+1) ≤ 2*√(n:ℝ) := by
    nlinarith [sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity),sq_sqrt (Nat.cast_nonneg n),sqrt_nonneg (n:ℝ)]
  have hnn : 0 ≤ p.survive n 0 := by
    unfold survive avg
    exact sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => p.nonneg _)
      (by unfold alive; split <;> norm_num)
  linarith only [mul_le_mul_of_nonneg_left hs hnn,(hl n hn').2,zero_lt_one (α := ℝ)]

end Walk

namespace CriticalSource
variable (s : CriticalSource)

def prefixChance (n : ℕ) := average (s.mask n)
  (fun m => prob (s.law n) (Record (s.law n) m (Fin.last n)))

def atRecord (n : ℕ) (t : Time n) (F : ℝ → ℝ) := average (s.mask n) (fun m =>
  prob (s.law n) (Record (s.law n) m t) * survival (s.law n) m t * F (survival (s.law n) m t))

def recordLaw (n : ℕ) (t : Time n) := s.atRecord n t (fun _ => 1)

/-- Given the first maximum at `t`, the suffix mask has the fresh mask law
weighted by survival at zero, not the original mask law. -/
theorem record_restart (n : ℕ) (t : Time n) (F : ℝ → ℝ) :
    s.atRecord n t F = s.prefixChance t.val * average (s.mask (n-t.val))
      (fun m => s.zeroProb (n-t.val) m * F (s.zeroProb (n-t.val) m)) := by
  obtain ⟨a,ha⟩ := t
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ha)
  subst n
  dsimp only
  rw [Nat.add_sub_cancel_left]
  unfold atRecord prefixChance
  simp only [prefix_prob,suffix_prob,mul_assoc]
  exact s.mask_split a b (fun m => prob (s.law a) (Record (s.law a) m (Fin.last a)))
    (fun m => s.zeroProb b m * F (s.zeroProb b m))

theorem record_factor (n : ℕ) (t : Time n) : s.recordLaw n t =
    s.prefixChance t.val * s.walk.survive (n-t.val) 0 := by
  unfold recordLaw; rw [s.record_restart,← peak_survival]; simp only [mul_one,zeroProb]

private lemma record_cell (n : ℕ) (t : Time n) : s.recordLaw n t = average (s.mask n)
    (fun m => cell (mass (s.law n)) (tau (s.law n) m) t) := by
  simp only [recordLaw,atRecord,mul_one,time_factorization]

theorem record_nonneg (n : ℕ) (t : Time n) : 0 ≤ s.recordLaw n t := by
  rw [record_cell]
  exact sum_nonneg fun m _ => mul_nonneg (s.mask_nonneg _ _) (sum_nonneg fun _ _ => (mass_pos _ _).le)

theorem record_total (n : ℕ) : ∑ t, s.recordLaw n t = 1 := by
  simp only [record_cell,average]; rw [sum_comm]
  have h m : ∑ t, cell (mass (s.law n)) (tau (s.law n) m) t = 1 := by
    unfold cell; rw [sum_fiberwise, mass_sum]
  simp only [← mul_sum,h,mul_one,mask_sum]

private lemma arcsine_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (i : Time n),
    s.recordLaw n i * √(i.val+1:ℝ) * √((n-i.val:ℕ)+1:ℝ) ≤ C := by
  obtain ⟨u,hu,hu'⟩ := s.walk.reversedSign.all_horizons
  obtain ⟨v,hv,hv'⟩ := s.walk.all_horizons
  refine ⟨u*v, by positivity, fun n i => ?_⟩
  have hp : 0 ≤ s.prefixChance i.val := by
    unfold prefixChance average prob
    exact sum_nonneg fun m _ => mul_nonneg (s.mask_nonneg _ _)
      (sum_nonneg fun x _ => by split; exact (mass_pos _ _).le; exact le_rfl)
  have h1 : s.prefixChance i.val * √(i.val+1:ℝ) ≤ u :=
    (mul_le_mul_of_nonneg_right (s.prefix_bound _) (sqrt_nonneg _)).trans (hu' _)
  rw [record_factor]
  apply le_trans _ (mul_le_mul_of_nonneg_right h1 hv.le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hv' (n-i.val)) (mul_nonneg hp (sqrt_nonneg _)))
  exact le_of_eq (by ring)

/-- No asymptotic input is required to control the logarithmic loss at the record. -/
theorem record_gap : Tendsto (fun n => logGap s.recordLaw n / logLength n) atTop (𝓝 0) := by
  obtain ⟨C,hc,hh⟩ := s.arcsine_bound
  exact arcsine_gap _ s.record_nonneg s.record_total C hc hh

theorem record_penalty (n : ℕ) :
    peakMean (s.law n) (s.mask n) - correctedPeak (s.law n) (s.mask n) =
      ∑ i, s.recordLaw n i * s.inputCost (n-i.val) := by
  have hid (m : Mask n) : expect (s.law n) (peak (s.law n) m) -
      expect (s.law n) (fun x => peak (s.law n) m x +
        log (survival (s.law n) m (tau (s.law n) m x))) =
      expect (s.law n) (fun x => -log (survival (s.law n) m (tau (s.law n) m x))) := by
    simp only [expect,mul_add,sum_add_distrib,mul_neg,sum_neg_distrib];ring
  calc
    _ = ∑ i, s.atRecord n i (fun u => -log u) := by
      unfold peakMean correctedPeak atRecord average
      rw [← sum_sub_distrib]; conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun m _ => by rw [← mul_sub,hid,survival_penalty_sum,mul_sum]
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [record_restart,record_factor,inputCost]
      have hq : s.walk.survive (n-i.val) 0 ≠ 0 := by
        obtain ⟨c,_,hc,_,hl⟩ := s.walk.survival_order
        rcases Nat.eq_zero_or_pos (n-i.val) with h|h
        · rw [h]; simp [Walk.survive,Walk.avg,Walk.alive,Walk.above]
        · intro he; have hh := (hl _ h).1; rw [he,zero_mul] at hh; linarith
      rw [mul_assoc, mul_div_cancel₀ _ hq]
      simp only [average,mul_assoc]

/-- At the true first maximum the logarithmic correction in the converse is
exactly complementary to the zero-barrier mask rate. -/
theorem corrected_rate {r : ℝ}
    (hr : Tendsto (fun n => s.maskCost n / logLength n) atTop (𝓝 r)) :
    Tendsto (fun n => (peakMean (s.law n) (s.mask n) - correctedPeak (s.law n) (s.mask n)) /
        logLength n) atTop (𝓝 (1/2-r)) := by
  simp only [record_penalty]
  exact transfer_of_small_log_gap s.recordLaw s.record_nonneg s.record_total s.inputCost
    (s.input_rate_iff.mpr hr) s.record_gap

/-- Reduction of the sharp entropy formula to the mask rate and a construction
with bounded excess over the shared-mask converse. The encoder may vary with `n`. -/
theorem sharp_entropy_of_bounded_excess {r C : ℝ}
    (hr : Tendsto (fun n => s.maskCost n / logLength n) atTop (𝓝 r))
    (he : ∀ᶠ n in atTop, ∃ f : Bits n → Bits n, Transmits f ∧
      average (s.mask n) (fun m => divergence (s.law n) m f) ≤
        correctedPeak (s.law n) (s.mask n) + C) :
    Tendsto (fun n => (peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n)) /
        logLength n) atTop (𝓝 (1/2-r)) := by
  have hi := s.corrected_rate hr
  have hl := hi.sub (logLength_tendsto.const_div_atTop C)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hi
  · filter_upwards [he] with n hn
    obtain ⟨f,hf,hg⟩ := hn
    have h : bestKL (s.law n) (s.mask n) ≤ correctedPeak (s.law n) (s.mask n)+C :=
      ((entropy_attained _ _).choose_spec.2 f hf).trans hg
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) (logLength_nonneg n)
  · exact Eventually.of_forall fun n => div_le_div_of_nonneg_right (sub_le_sub_left
      (entropy_optimum (s.law n) (s.mask n) (s.mask_nonneg n) (s.mask_sum n)).2.1 _)
        (logLength_nonneg n)

private lemma mask_nonnegative (n : ℕ) (hn : 0 < n) : 0 ≤ s.maskCost n := by
  have hn' : 0 < survivalMass (s.mask n) (s.zeroProb n) := by
    change 0 < average (s.mask n) (fun m => prob (s.law n) (fun x => peak (s.law n) m x ≤ 0))
    rw [peak_survival]
    obtain ⟨c,_,hc,_,h⟩ := s.walk.survival_order
    exact pos_of_mul_pos_left (hc.trans_le (h n hn).1) (sqrt_nonneg _)
  let w := tiltedMask (s.mask n) (s.zeroProb n)
  have hsum : ∑ m, w m = 1 := tiltedMask_sum _ _ hn'
  have hz : (0:ℝ) = ∑ m, (w m - s.mask n m) := by rw [sum_sub_distrib,hsum,mask_sum,sub_self]
  rw [hz]
  unfold maskCost finiteKL
  refine sum_le_sum fun m _ => ?_
  have hp : 0 ≤ s.zeroProb n m := by
    unfold zeroProb prob; apply sum_nonneg; intro x _; split
    · exact (mass_pos _ _).le
    · exact le_rfl
  have hw : 0 ≤ w m := div_nonneg (mul_nonneg (s.mask_nonneg _ _) hp) hn'.le
  change w m - s.mask n m ≤ w m * log (w m / s.mask n m)
  rcases hw.eq_or_lt with h|h
  · rw [← h,zero_mul]; exact sub_nonpos.mpr (s.mask_nonneg _ _)
  have hm : 0 < s.mask n m := by
    rcases (s.mask_nonneg n m).eq_or_lt with h0|h0
    · simp [w,tiltedMask,← h0] at h
    · exact h0
  have he := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hm h)) h.le
  rw [log_div hm.ne' h.ne',mul_sub (w m) (s.mask n m / w m),mul_div_cancel₀ _ h.ne'] at he
  rw [log_div h.ne' hm.ne']; linarith

/-- Uniform in block length. No coupling, entropy-rate limit or record-time
asymptotic is needed for the one-half coefficient in the converse. -/
theorem entropy_half_bound : ∃ B : ℝ, ∀ n : ℕ,
    peakMean (s.law n) (s.mask n) - bestKL (s.law n) (s.mask n) ≤ logLength n/2+B := by
  obtain ⟨c,_,hc,_,hl⟩ := s.walk.survival_order
  let B := max (s.inputCost 0) (-log c)
  have hinput (m : ℕ) : s.inputCost m ≤ logLength m/2+B := by
    rcases Nat.eq_zero_or_pos m with hm|hm
    · subst m
      exact le_add_of_nonneg_of_le (div_nonneg (logLength_nonneg _) (by norm_num)) (le_max_left _ _)
    have hp : 0 < s.walk.survive m 0 := pos_of_mul_pos_left (hc.trans_le (hl m hm).1) (sqrt_nonneg _)
    have hs := log_le_log hc ((hl m hm).1.trans (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (show (m:ℝ) ≤ m+1 by linarith)) hp.le))
    rw [log_mul hp.ne' (by positivity),log_sqrt (by positivity)] at hs
    have hb : -log c ≤ B := le_max_right _ _
    unfold logLength; linarith [s.mask_nonnegative m hm,s.costs_add m hm]
  refine ⟨B,fun n => ?_⟩
  have ho := (entropy_optimum (s.law n) (s.mask n) (s.mask_nonneg n) (s.mask_sum n)).2.1
  apply (sub_le_sub_left ho _).trans
  rw [record_penalty]
  calc
    _ ≤ ∑ i, s.recordLaw n i * (logLength n/2+B) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hinput _).trans ?_)
        (s.record_nonneg n i)
      linarith only [logLength_mono (Nat.sub_le n i.val)]
    _ = _ := by rw [← sum_mul,record_total,one_mul]

end CriticalSource
end
end CriticalOverlap
