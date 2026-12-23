import Spectrum

namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

/-- Compare the spectral law with the uniform law on the Walsh support. -/
theorem spectral_cap {n : ℕ} (f : Cube n → ℝ) (hf : f ≠ 0) :
    spectralEntropy f ≤ logb 2 (sp f) ∧ logb 2 (sp f) ≤ (n : ℝ) := by
  have energy : 0 < ∑ u, walsh f u ^ 2 := by
    rw [parseval_walsh]
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    exact mul_pos (by positivity) (sum_pos' (fun _ _ => sq_nonneg _)
      ⟨x, mem_univ _, sq_pos_of_ne_zero hx⟩)
  have off (u : Cube n) (hu : u ∉ wsupp f) : spectralLaw f u = 0 := by
    simp [wsupp] at hu
    simp [spectralLaw, hu]
  have total : ∑ u ∈ wsupp f, spectralLaw f u = 1 := by
    rw [sum_subset (subset_univ _) (fun u _ hu => off u hu)]
    unfold spectralLaw
    rw [← sum_div, div_self energy.ne']
  have hs : 0 < (sp f : ℝ) := by
    apply Nat.cast_pos.mpr
    apply Nat.pos_of_ne_zero
    intro h
    rw [card_eq_zero.mp h, sum_empty] at total
    exact zero_ne_one total
  constructor
  · unfold spectralEntropy
    rw [← sum_subset (subset_univ (wsupp f)) (fun u _ hu => by rw [off u hu, zero_mul])]
    have uniform : ∑ _u ∈ wsupp f, (sp f : ℝ)⁻¹ ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, show (wsupp f).card = sp f from rfl, mul_inv_cancel₀ hs.ne']
    have bound := gibbs (wsupp f) (spectralLaw f) (fun _ => (sp f : ℝ)⁻¹)
      (fun _ _ => div_nonneg (sq_nonneg _) energy.le) (fun _ _ => inv_pos.mpr hs) total uniform
    simpa only [one_div, inv_inv, ← sum_mul, total, one_mul] using bound
  · have size : (sp f : ℝ) ≤ 2 ^ n := by
      rw [← card_cube]
      exact Nat.cast_le.mpr (card_le_univ (wsupp f))
    have bound := logb_le_logb_of_le (b := 2) one_lt_two hs size
    rwa [logb_pow, logb_self_eq_one (by norm_num), mul_one] at bound

end
end AffineCoverRank.Flats
