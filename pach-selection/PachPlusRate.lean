module

public import PachStarRate

@[expose] public section
noncomputable section
namespace PachSelection
open Real Filter Topology PlusCell PlusPerm

lemma alphaPlus_log {k : ℕ} (hk : 0 < k) :
    log k/2 + log (alphaPlus k)/k =
      (log k/2 - log ((k.factorial:ℝ)*ballKappa (k+1))/k) + log (determinantFloor (k+1))/k/2 +
      log (scale k) - (log 4+1)/k - 2.5*(log ((k:ℝ)+1)/k) - ((k:ℝ)+1)/k*log (1+eta k) := by
  have hb := ballKappa_pos (Nat.succ_pos k)
  have hg := determinantFloor_pos (Nat.succ_pos k)
  have hx : (0:ℝ) < k := by positivity
  have hs := (parameters hk).2.2
  have he := PlusDraw.eta_nonneg hk
  have hd : (0:ℝ) < k+1 := by positivity
  have hn : 0 < 1+eta k := by positivity
  have hden : log (4 * exp 1 * ((k:ℝ)+1)^2 * √((k:ℝ)+1) * k.factorial * ballKappa (k+1) *
      (1+eta k)^(k+1)) = log 4+1+2.5*log ((k:ℝ)+1)+log ((k.factorial:ℝ)*ballKappa (k+1))+
      ((k:ℝ)+1)*log (1+eta k) := by
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_succ,
      mul_assoc _ (k.factorial:ℝ),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp,log_pow,log_sqrt hd.le,Nat.cast_ofNat]
    ring
  unfold alphaPlus
  dsimp only
  rw [log_div (by positivity) (by positivity),hden,log_mul (by positivity) (by positivity),
    log_sqrt hg.le,log_pow]
  field_simp
  ring

/-- Theorem 2′ improves the normalized exponential base to `1/√(2π)`.
All schedule and factorial factors are those of the actual guarantee. -/
theorem alphaPlus_limit :
    Tendsto (fun k : ℕ => √(k:ℝ)*alphaPlus k ^ (1/(k:ℝ))) atTop (𝓝 (1/√(2*π))) := by
  apply normalized_log_to_root (by positivity)
    ((eventually_gt_atTop 0).mono (fun _ hk => PlusDraw.alphaPlus_pos hk))
  have hcost := (tendsto_const_nhds (x := log 4+1)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := plus_scale_limit.log one_ne_zero
  have he := (plus_eta_limit.const_add 1).log (by norm_num)
  have h := ((((shifted_baseLog_limit.add (determinantFloor_log_limit.div_const 2)).add hs).sub
    hcost).sub (log_succ_div.const_mul 2.5)).sub (succ_div_self.mul he)
  simp only [add_zero,log_one,mul_zero,sub_zero] at h
  rw [log_div (by norm_num) (by positivity),log_one,log_sqrt (by positivity),
    show 0-log (2*π)/2 = (1-log (2*π))/2 + -1/2 by ring]
  exact h.congr' ((eventually_gt_atTop 0).mono (fun _ hk => (alphaPlus_log hk).symm))

end PachSelection
