module

public import PachPlusScale
public import PachRate

@[expose] public section
noncomputable section
namespace PachSelection
open Filter Topology Real

lemma log_succ_div : Tendsto (fun k : ℕ => log ((k:ℝ)+1)/k) atTop (𝓝 0) := by
  simpa only [pow_one] using succ_log_pow 1

lemma succ_div_self : Tendsto (fun k : ℕ => ((k:ℝ)+1)/k) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_add 1
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [add_div,div_self (by positivity : (k:ℝ) ≠ 0),one_div]
  rfl

/-- The logarithmic determinant floor pays exactly one natural unit per
retained dimension. This uses the `k+1` colors, not a `k`-color substitute. -/
theorem determinantFloor_log_limit :
    Tendsto (fun k : ℕ => log (determinantFloor (k+1))/k) atTop (𝓝 (-1)) := by
  have ht := (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)).log
    (by positivity)
  have h := ((ht.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add
    ((((tendsto_const_nhds (x := log 2)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))).add
      log_succ_div).const_mul (1/2))).sub succ_div_self
  norm_num at h
  apply h.congr'
  filter_upwards with k
  have hd : (0:ℝ) < ↑(k+1 : ℕ) := by positivity
  simp only [Stirling.log_stirlingSeq_formula,determinantFloor]
  rw [log_div hd.ne' (exp_pos 1).ne',log_exp,log_mul (by norm_num) hd.ne',
    log_div (by positivity) (by positivity),log_pow,Nat.cast_succ]
  ring

/-- Normalized logarithm for the factorial times ball volume in dimension `k`. -/
def baseLog (k : ℕ) := log k/2 - log ((k.factorial:ℝ)*ballKappa k)/k

theorem baseLog_limit : Tendsto baseLog atTop (𝓝 ((1-log (2*π))/2)) := by
  obtain ⟨C,_,h⟩ := factorial_ball_log_bound
  let L := (1-log (2*π))/2
  have hlog : Tendsto (fun k : ℕ => log k / (k:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr : Tendsto (fun k : ℕ => (C+log k)/k) atTop (𝓝 0) := by
    simpa only [add_div,zero_add] using ((tendsto_const_nhds (x := C)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).add hlog
  have he : ∀ᶠ k : ℕ in atTop, |baseLog k - L| ≤ (C+log k)/k := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hp : (0:ℝ) < k := by positivity
    rw [le_div_iff₀ hp,show |baseLog k-L| *(k:ℝ) = |(baseLog k-L)*(k:ℝ)| by
      rw [abs_mul,abs_of_pos hp]]
    rw [show (baseLog k-L)*(k:ℝ) = -(log ((k.factorial:ℝ)*ballKappa k) +
      (k:ℝ)/2*(1-log (2*π)-log k)) by unfold baseLog L; field_simp; ring,abs_neg]
    exact h k hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using herr.neg.const_add L)
    (by simpa using herr.const_add L) ?_ ?_
  · filter_upwards [he] with k hk
    linarith only [(abs_le.mp hk).1]
  · filter_upwards [he] with k hk
    linarith only [(abs_le.mp hk).2]

/-- The shift to `κ_{k+1}` in the sharp lower bound does not affect the
normalized exponential base. The factorial still has argument `k`. -/
theorem shifted_baseLog_limit :
    Tendsto (fun k : ℕ => log k/2 - log ((k.factorial:ℝ)*ballKappa (k+1))/k)
      atTop (𝓝 ((1-log (2*π))/2)) := by
  have h := ((succ_div_self.mul (baseLog_limit.comp (tendsto_add_atTop_nat 1))).sub
    ((succ_div_self.log one_ne_zero).div_const 2)).add (log_succ_div.div_const 2)
  simp only [one_mul,log_one,zero_div,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hp := ballKappa_pos (Nat.succ_pos k)
  have hx : (0:ℝ) < k := by positivity
  simp only [Function.comp_apply,baseLog,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  rw [log_div (by positivity) hx.ne',mul_assoc ((k:ℝ)+1) (k.factorial:ℝ),
    log_mul (by positivity) (by positivity)]
  field_simp
  ring

end PachSelection
