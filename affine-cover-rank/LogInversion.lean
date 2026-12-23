import Bounds

/-! Numerical inversion for Corollary 3. -/
namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

private lemma loglog_factors {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ logb 2 (2 + r) ∧ 1 ≤ logb 2 (logb 2 (4 + r)) := by
  have h4 : 2 ≤ logb 2 (4 + r) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith), two_rpow_two]
    linarith
  constructor
  · rw [le_logb_iff_rpow_le (by norm_num) (by linarith), rpow_one]
    linarith
  · rwa [le_logb_iff_rpow_le (by norm_num) (by linarith), rpow_one]

theorem loglog_one {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ logb 2 (2 + r) * logb 2 (logb 2 (4 + r)) := by
  obtain ⟨hy, hz⟩ := loglog_factors hr
  exact one_le_mul_of_one_le_of_one_le hy hz

/-- Absorb the logarithm of `L` at scale `D * log₂(2 + r)`, then bound the
remaining iterated logarithm using the shift by four in Corollary 3. -/
theorem invert_log_price {L D r : ℝ} (hl : 1 ≤ L) (hd : 1 ≤ D) (hr : 1 ≤ r)
    (h : L / logb 2 (2 * L) ≤ D * logb 2 (2 + r)) :
    L ≤ (4 * D * (3 + logb 2 D)) * (logb 2 (2 + r) * logb 2 (logb 2 (4 + r))) := by
  obtain ⟨hy, hz⟩ := loglog_factors hr
  set y := logb 2 (2 + r)
  set z := logb 2 (logb 2 (4 + r))
  have hA : 1 ≤ D * y := one_le_mul_of_one_le_of_one_le hd hy
  have hL : 0 ≤ logb 2 L := logb_nonneg (by norm_num) hl
  rw [logb_mul (by norm_num) (by linarith), logb_self_eq_one (by norm_num),
    div_le_iff₀ (by positivity)] at h
  have hprice : L ≤ D * y * (1 + logb 2 (2 + L)) := by
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact add_le_add le_rfl (logb_le_logb_of_le (by norm_num) (by linarith) (by linarith))
  have hlog : logb 2 y ≤ z := by
    apply logb_le_logb_of_le (by norm_num) (by linarith)
    exact logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hD : 0 ≤ logb 2 D := logb_nonneg (by norm_num) hd
  calc
    L ≤ 2 * (D * y) * (1 + logb 2 (D * y) + 2) := absorb (by linarith) hA hprice
    _ ≤ 2 * (D * y) * (2 * (3 + logb 2 D) * z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [logb_mul (by linarith) (by linarith)]
      linarith only [hlog, hz, hD, mul_nonneg hD (sub_nonneg.mpr hz)]
    _ = (4 * D * (3 + logb 2 D)) * (y * z) := by ring

end
end AffineCoverRank.Flats
