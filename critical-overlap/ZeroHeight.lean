module
public import BarrierLimit

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Real Finset Filter
open scoped Classical Topology
variable (s : CriticalSource)

def zeroHeight (n : ℕ) :=
  ∑ m, tiltedMask (s.mask n) (s.zeroProb n) m *
    s.height (windowTime n) (logLength n ^ 2) (windowShift n) (logLength n) m

private lemma zeroHeight_bound (ha : 1/2 ≤ s.a) (n : ℕ) (hp : 0 < s.walk.survive n 0) :
    |s.inputCost n - s.zeroHeight n| ≤
      log (s.walk.survive (n-(windowTime n).val)
        (logLength n ^ 2 + (windowTime n).val * |log (1-s.a)|) / s.walk.survive n 0) +
      |windowShift n| + exp (-logLength n) / s.walk.survive n 0 := by
  have hq : survivalMass (s.mask n) (s.zeroProb n) = s.walk.survive n 0 := s.peak_survival n 0
  have hn (m : Mask n) : 0 ≤ s.zeroProb n m :=
    sum_nonneg fun x _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl]
  have hv (m : Mask n) : s.zeroProb n m ≤ s.freshChance (windowTime n) (logLength n ^ 2) m := by
    calc
      _ ≤ s.peakChance n (logLength n ^ 2) m := by
        unfold zeroProb peakChance prob
        refine sum_le_sum fun x _ => ?_
        split_ifs with h h' <;> first | exact le_rfl | exact (mass_pos _ _).le |
          exact (h' (h.trans (sq_nonneg _))).elim
      _ ≤ _ := s.peak_prob_le_suffixChance (windowTime n) ha m _
  have he := clippedHeight_mean_abs (s.mask_nonneg n) (s.mask_sum n) hn
    (fun _ => prob_le_one _ _) hv (hq.symm ▸ hp) (windowShift n) (logLength n)
  rw [s.freshChance_mean, hq] at he
  have hc : s.inputCost n = ∑ m, tiltedMask (s.mask n) (s.zeroProb n) m * -log (s.zeroProb n m) := by
    simp only [inputCost, tiltedMask, hq, div_mul_eq_mul_div, ← sum_div]
  have ht (m : Mask n) : 0 ≤ tiltedMask (s.mask n) (s.zeroProb n) m :=
    div_nonneg (mul_nonneg (s.mask_nonneg n m) (hn m)) (hp.le.trans_eq hq.symm)
  rw [hc, zeroHeight, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [← mul_sub, abs_mul, abs_of_nonneg (ht _)]
  exact he

/-- The fresh suffix height also approximates information under the zero-barrier tilt. -/
theorem zeroHeight_error (ha : 1/2 ≤ s.a) :
    Tendsto (fun n => s.inputCost n / logLength n - s.zeroHeight n / logLength n) atTop (𝓝 0) := by
  obtain ⟨c,_,hc,_,hlow⟩ := s.walk.survival_order
  obtain ⟨_,C,_,hC,h⟩ := s.window_survival_bounds
  have upper := (logLength_tendsto.const_div_atTop (log (C/c) + 1/c)).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logLength_tendsto).const_mul 33)
  rw [mul_zero, add_zero] at upper
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ upper
  filter_upwards [h, eventually_gt_atTop 0, logLength_tendsto.eventually_ge_atTop 1]
    with n hn hn0 hl
  let l := logLength n
  let k := (windowTime n).val
  let q := s.walk.survive n 0
  let v := s.walk.survive (n-k) (l^2 + k * |log (1-s.a)|)
  have hs : 0 < √(n:ℝ) := by positivity
  have hq := (hlow n hn0).1
  have hp : 0 < q := pos_of_mul_pos_left (hc.trans_le hq) hs.le
  have hv : 0 < v := hp.trans_le ((s.walk.survive_prefix_le le_rfl (sq_nonneg l)).trans hn.2.1)
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hr : log (v / q) ≤ log (C/c) + 8 * log l := by
    have he : v / q ≤ C/c * l^8 := by
      rw [← mul_div_mul_right v q hs.ne', div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) hn.2.2 hc hq
    refine (log_le_log (by positivity) he).trans_eq ?_
    rw [log_mul (by positivity) (by positivity), log_pow]; norm_num
  have ht : exp (-l) / q ≤ 1/c := by
    rw [← mul_div_mul_right _ q hs.ne']
    refine div_le_div₀ zero_le_one ?_ hc hq
    rw [show l = log ((n:ℝ)+1) from rfl, exp_neg, exp_log (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one, sqrt_le_left (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : |windowShift n| = 25 * log l := abs_of_nonneg (mul_nonneg (by norm_num) (log_nonneg hl))
  change |s.inputCost n / l - s.zeroHeight n / l| ≤ (log (C/c) + 1/c) / l + 33 * (log l / l)
  rw [← sub_div, abs_div, abs_of_pos hl0, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hl0.le
  refine (s.zeroHeight_bound ha n hp).trans ?_
  change log (v/q) + |windowShift n| + exp (-l)/q ≤ _
  linarith only [hr, ht, hd]

end
end CriticalOverlap.CriticalSource
