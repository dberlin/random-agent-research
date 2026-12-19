module
public import WindowTail
public import SharpSurvival

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real Finset Filter
open scoped Classical Topology
variable (s : CriticalSource)

def largeTilt (n : ℕ) := tiltedMask (s.mask n) (s.peakChance n (logLength n ^ 2))

def largeCost (n : ℕ) := ∑ m, s.largeTilt n m * -log (s.peakChance n (logLength n ^ 2) m)

def averageHeight (n : ℕ) (d : ℝ) :=
  ∑ m, s.largeTilt n m * s.height (windowTime n) (logLength n ^ 2) d (logLength n) m

/-- Both signs of the clipping shift have the same normalized conditional
mean as the information content of the high-barrier event. -/
theorem height_limit (ha : 1/2 ≤ s.a) {γ : ℝ}
    (hq : Tendsto (fun n => s.largeCost n / logLength n) atTop (𝓝 γ))
    (d : ℕ → ℝ) (hd : ∀ n, |d n| = |windowShift n|) :
    Tendsto (fun n => s.averageHeight n (d n) / logLength n) atTop (𝓝 γ) := by
  obtain ⟨c,C,hc,_,h⟩ := s.window_survival_bounds
  have hi := hq.add s.window_height_error_tendsto
  have lo := hq.sub s.window_height_error_tendsto
  rw [add_zero] at hi
  rw [sub_zero] at lo
  have hh : ∀ᶠ n : ℕ in atTop,
      |s.largeCost n / logLength n - s.averageHeight n (d n) / logLength n| ≤
        (log (s.walk.survive (n-(windowTime n).val)
          (logLength n ^ 2 + (windowTime n).val * |log (1-s.a)|) /
          s.walk.survive n (logLength n ^ 2)) + |windowShift n| +
          exp (-logLength n) / s.walk.survive n (logLength n ^ 2)) / logLength n := by
    filter_upwards [h] with n hn
    have hp := pos_of_mul_pos_left (hc.trans_le hn.1) (sqrt_nonneg _)
    have hm (m : Mask n) : 0 ≤ s.largeTilt n m := by
      have hq' : 0 ≤ s.peakChance n (logLength n ^ 2) m :=
        sum_nonneg fun x _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl]
      unfold largeTilt tiltedMask
      exact div_nonneg (mul_nonneg (s.mask_nonneg n m) hq')
        (hp.le.trans_eq (s.peak_survival n _).symm)
    rw [← sub_div, abs_div, abs_of_nonneg (logLength_nonneg n)]
    apply div_le_div_of_nonneg_right _ (logLength_nonneg n)
    unfold largeCost averageHeight
    rw [← sum_sub_distrib, ← hd n]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [← mul_sub, abs_mul, abs_of_nonneg (hm _)]
    exact s.height_error (windowTime n) ha hp (d n) (logLength n)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [hh] with n hn
    exact sub_le_comm.mp (le_of_abs_le hn)
  · filter_upwards [hh] with n hn
    exact sub_le_iff_le_add'.mp (le_of_abs_le ((abs_sub_comm _ _).trans_le hn))

def highBarrier (n : ℕ) := average (s.mask n) (fun m => prob (s.law n)
  (s.twoStage (windowTime n) m (s.height (windowTime n) (logLength n ^ 2)
    (windowShift n) (logLength n) m) (logLength n)))

def lowBarrier (n : ℕ) := average (s.mask n) (fun m => prob (s.law n) (fun x =>
  let H := s.height (windowTime n) (logLength n ^ 2) (-windowShift n) (logLength n) m
  0 < H ∧ s.twoStage (windowTime n) m H (-3*logLength n) x))

/-- The comparison error in (2), with the clipped barrier as its test. -/
def barrierError (P d : ℕ → ℝ) (n : ℕ) :=
  √(n:ℝ) / logLength n * P n -
    (√(n:ℝ) / logLength n ^ 2 * s.walk.survive n (logLength n ^ 2)) *
      (s.averageHeight n (d n) / logLength n)

/-- The information estimate in (1) and the two comparisons in (2)
suffice. The survival constant is determined by the step law. -/
theorem overlap_of_barrier_comparison (ha : 1/2 ≤ s.a) {γ : ℝ}
    (hq : Tendsto (fun n => s.largeCost n / logLength n) atTop (𝓝 γ))
    (hl : Tendsto (s.barrierError s.lowBarrier (fun n => -windowShift n)) atTop (𝓝 0))
    (hu : Tendsto (s.barrierError s.highBarrier windowShift) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => √(n:ℝ) / logLength n * bestOverlap (s.law n) (s.mask n))
      atTop (𝓝 (√(2 / π) / s.walk.sigma * γ)) := by
  have hs := s.walk.sharp_survival
  have low := hl.add (hs.mul (s.height_limit ha hq (fun n => -windowShift n) (fun _ => abs_neg _)))
  have high := hu.add (hs.mul (s.height_limit ha hq windowShift (fun _ => rfl)))
  simp only [barrierError, sub_add_cancel, zero_add] at low high
  have lo := low.mul ((tendsto_const_nhds (x := (1:ℝ))).sub window_cost_tendsto)
  have hi := high.add s.window_tail_tendsto
  rw [sub_zero, mul_one] at lo
  rw [add_zero] at hi
  have hb (n : ℕ) := s.clipped_overlap (windowTime n) ha (A := logLength n ^ 2)
    (d := windowShift n) (logLength_nonneg n)
    (le_trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (logLength_nonneg n)) (sq_nonneg _))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · refine Eventually.of_forall fun n => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb n).1 (div_nonneg (sqrt_nonneg _) (logLength_nonneg _))
  · refine Eventually.of_forall fun n => ?_
    dsimp only
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hb n).2 (div_nonneg (sqrt_nonneg _) (logLength_nonneg _))

end
end CriticalOverlap.CriticalSource
