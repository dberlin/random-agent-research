module

public import UniformPolynomial
public import UniformIntervalIntegrals

@[expose] public section
namespace GaussianOrthoplex.Uniform

private theorem scaled_identity (b l : ℝ) :
    (-l) ^ 3 * (1 - b) ^ 2 * (6 * cost b l - 4 * mass b l + mass b l ^ 2) =
      polynomial (1 - b) (l * (b - 1)) := by
  calc
    _ = (1 - b) ^ 2 * (-6 * (l ^ 3 * cost b l) + 4 * l ^ 2 * (l * mass b l) -
        l * (l * mass b l) ^ 2) := by ring
    _ = _ := by
      rw [cost_scaled, mass_scaled]
      unfold polynomial
      ring

/-- The uniform tilt bound on exactly the interval family arising from the secants. -/
theorem interval_bound {b : ℝ} (hb : -3 / 2 ≤ b) (hu : b ≤ -1 / 2) (l : ℝ) :
    2 * mass b l / 3 - mass b l ^ 2 / 6 ≤ cost b l ∧
      (cost b l = 2 * mass b l / 3 - mass b l ^ 2 / 6 → -1 ≤ b) := by
  have hL : 0 < 1 - b := by linarith
  let G := 6 * cost b l - 4 * mass b l + mass b l ^ 2
  suffices h : 0 ≤ G ∧ (G = 0 → 1 - b ≤ 2) by
    unfold G at h
    refine ⟨by linarith only [h.1], fun he => ?_⟩
    have h' := h.2 (by linarith only [he])
    linarith only [h']
  rcases lt_trichotomy l 0 with hl | hl | hl
  · have hz := mul_pos_of_neg_of_neg hl (show b - 1 < 0 by linarith)
    have hp := polynomial_positive hL.le hz
    rw [← scaled_identity] at hp
    have hc : 0 < (-l) ^ 3 * (1 - b) ^ 2 := mul_pos (pow_pos (neg_pos.mpr hl) 3) (sq_pos_of_pos hL)
    exact ⟨nonneg_of_mul_nonneg_right hp.1 hc, fun h => hp.2 (mul_eq_zero.mpr (Or.inr h))⟩
  · unfold G
    rw [hl, cost_untilted]
    refine ⟨by positivity, fun he => ?_⟩
    by_contra! hh
    have hp := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hL) (sq_pos_of_pos (sub_pos.mpr hh))
    exact hp.ne' he
  · have hz := mul_pos hl hL
    have hp := polynomial_negative hL.le (by linarith) hz
    rw [show -(l * (1 - b)) = l * (b - 1) by ring, ← scaled_identity] at hp
    have hc : (-l) ^ 3 * (1 - b) ^ 2 < 0 := by
      rw [show (-l) ^ 3 = -(l ^ 3) by ring]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hl 3)) (sq_pos_of_pos hL)
    refine ⟨?_, fun h => hp.2 (mul_eq_zero.mpr (Or.inr h))⟩
    by_contra! hn
    exact hp.1.not_gt (mul_pos_of_neg_of_neg hc hn)

end GaussianOrthoplex.Uniform
