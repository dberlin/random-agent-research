import Walsh

namespace AffineCoverRank.Flats
open Real Finset
noncomputable section

theorem entropy_compare {H L w r δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hl : 1 ≤ L)
    (hw : 1 ≤ w) (hr : 1 ≤ r) (hs : H ≤ L) (bound : H ≤ logb 2 r + 3/δ + 2) :
    H ≤ logb 2 r + logb 2 L + w + logb 2 (1/δ) + 6 + 5.76 * (w*L^2/δ)^((1:ℝ)/3) ∧
    (0 < H → let α := H/L;
      (∀ θ : ℝ, 0 < θ → θ < 1/2 → (1-2*θ)*H ≤ w + logb 2 (16*r*L/δ) + 2 +
        7.08*w/(δ*θ^2*α^2)) ∧ 3/4*H ≤ w + logb 2 (16*r*L/δ) + 2 + 453*w/(δ*α^2)) := by
  have lp : 0 < L := by linarith
  have rp : 0 < r := by linarith
  have wp : 0 < w := by linarith
  constructor
  · have lr : 0 ≤ logb 2 r := logb_nonneg (by norm_num) hr
    have ll : 0 ≤ logb 2 L := logb_nonneg (by norm_num) hl
    have ld : 0 ≤ logb 2 (1/δ) := logb_nonneg (by norm_num) (by
      rw [le_div_iff₀ hδ, one_mul]; exact h1)
    have root : min L (1/δ) ≤ (w*L^2/δ)^((1:ℝ)/3) := by
      apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
      rw [← Real.rpow_mul_natCast (by positivity), show (1:ℝ)/3 * (3:ℕ) = 1 by norm_num,
        Real.rpow_one]
      calc
        _ = min L (1/δ)^2 * min L (1/δ) := by ring
        _ ≤ L^2 * (1/δ) := mul_le_mul (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2)
          (min_le_right _ _) (by positivity) (by positivity)
        _ ≤ w*L^2/δ := by
          rw [← mul_div_assoc, mul_one]
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg L) hw) hδ.le
    rcases le_total L (1/δ) with h | h
    · rw [min_eq_left h] at root
      linarith
    · rw [min_eq_right h] at root
      rw [show (3:ℝ)/δ = 3*(1/δ) by ring] at bound
      linarith [one_div_pos.mpr hδ]
  · intro hH α
    have ap : 0 < α := div_pos hH lp
    have a1 : α ≤ 1 := (div_le_one lp).mpr hs
    have asq : α^2 ≤ 1 := by nlinarith
    have lg : logb 2 r ≤ logb 2 (16*r*L/δ) := by
      apply logb_le_logb_of_le (by norm_num) rp
      rw [le_div_iff₀ hδ]
      nlinarith [mul_le_mul_of_nonneg_left h1 rp.le, mul_le_mul_of_nonneg_left hl rp.le]
    have price (x c : ℝ) (xp : 0 < x) (x1 : x ≤ 1) (hc : 3 ≤ c) :
        3/δ ≤ c*w/(δ*x) := by
      rw [div_le_div_iff₀ hδ (mul_pos hδ xp), mul_comm δ x, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith) hδ.le
    constructor
    · intro θ ht hu
      have tsq : θ^2 * α^2 ≤ 1 :=
        (mul_le_of_le_one_right (sq_nonneg θ) asq).trans (by nlinarith)
      have p := price _ 7.08 (by positivity) tsq (by norm_num)
      rw [← mul_assoc] at p
      linarith [mul_pos ht hH]
    · linarith [price _ 453 (by positivity) asq (by norm_num)]

end
end AffineCoverRank.Flats
