module

public import UniformInterval

@[expose] public section
open Real
namespace GaussianOrthoplex.Uniform

/-- Keep a positive fifth-order remainder, even when the square in the lower
    bound for a positive parameter vanishes. -/
private theorem positive_remainder (L : ℝ) (hL : 0 ≤ L) :
    Jet 2 (6 * L ^ 2 - 18 * L + 8) (-12 * L ^ 2 + 16 * L) (12 * L ^ 2) L 0
      (-12 * L ^ 2) (-17 * L) (-8) (-2 * (L - 2) ^ 2)
      (-(3 * L - 4) * (L - 2) / 2) (-((3 * L - 4) ^ 2) / 32 - 1 / 8) := by
  refine jet_fifth (by ring) (by ring) (by ring) (by ring) (by ring) ?_
  intro x hx
  have he := add_one_le_exp x
  have h1 : 1 ≤ exp x := by linarith only [he, hx]
  have h2 : 0 ≤ 48 * L ^ 2 - 52 * L + 80 := by
    linarith only [sq_nonneg (24 * L - 13)]
  have h3 : 0 ≤ 72 * L ^ 2 - 200 * L + 160 - 120 * ((3 * L - 4) ^ 2 / 32 + 1 / 8) := by
    linarith only [sq_nonneg (153 * L - 220)]
  have h4 : 0 ≤ 6 * L ^ 2 + 14 * L + 8 := by positivity
  have hs := mul_nonneg (show 0 ≤ 32 * L * x + 80 * L by positivity) (sub_nonneg.mpr he)
  rw [two_mul x, exp_add]
  linarith only [mul_nonneg hs (exp_pos x).le,
    mul_nonneg (mul_nonneg h4 (sq_nonneg x)) (exp_pos x).le,
    mul_nonneg (mul_nonneg h2 hx) (exp_pos x).le, mul_nonneg h3 (exp_pos x).le,
    mul_nonneg (sq_nonneg (3 * L - 4)) (sub_nonneg.mpr h1), h1]

private theorem positive_strict {L z : ℝ} (hL : 0 ≤ L) (hz : 0 < z) :
    0 < polynomial L z := by
  have hj := positive_remainder L hL z hz.le
  rw [two_mul z, exp_add] at hj
  unfold polynomial
  linarith only [hj, pow_pos hz 5,
    mul_nonneg (pow_pos hz 3).le (sq_nonneg (L - 2 + (3 * L - 4) * z / 8))]

private theorem negative_strict {L x : ℝ} (hL : 0 ≤ L) (hu : L ≤ 5 / 2) (hx : 0 < x) :
    polynomial L (-x) < 0 := by
  have hj := jet_negative L hL hu x hx.le
  rw [neg_one_mul] at hj
  let B := (8 * x ^ 2 - 17 * L * x + 12 * L ^ 2) * exp x + L * x * exp (-x) -
    12 * L ^ 2 + (-12 * L ^ 2 + 16 * L) * x + (-6 * L ^ 2 + 18 * L - 8) * x ^ 2
  have hb : 0 < B := by
    unfold B
    by_cases he : L = 2
    · subst L
      linarith only [hj, pow_pos hx 5]
    · have hp := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr he)) (pow_pos hx 4)
      linarith only [hj, hp, mul_nonneg (sq_nonneg (L - 2 - x / 4)) (pow_pos hx 3).le]
  have flip : polynomial L (-x) = -exp (-x) * B := by
    have he : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    unfold polynomial B
    linear_combination (8 * x ^ 2 - 17 * L * x + 12 * L ^ 2) * he
  rw [flip]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos _)) hb

private theorem polynomial_zero {b l : ℝ}
    (he : cost b l = 2 * mass b l / 3 - mass b l ^ 2 / 6) :
    polynomial (1-b) (l * (b-1)) = 0 := by
  calc
    _ = (1 - b) ^ 2 * (-6 * (l ^ 3 * cost b l) + 4 * l ^ 2 * (l * mass b l) -
        l * (l * mass b l) ^ 2) := by
      rw [cost_scaled, mass_scaled]
      unfold polynomial
      ring
    _ = 0 := by rw [he]; ring

theorem interval_eq_mass {b l : ℝ} (hb : -3 / 2 ≤ b) (hu : b ≤ -1 / 2)
    (he : cost b l = 2 * mass b l / 3 - mass b l ^ 2 / 6) : mass b l = 2 := by
  have hL : 0 < 1-b := by linarith
  have hz := polynomial_zero he
  have hl : l = 0 := by
    rcases lt_trichotomy l 0 with h | h | h
    · exact ((positive_strict hL.le (mul_pos_of_neg_of_neg h (show b-1 < 0 by linarith))).ne' hz).elim
    · exact h
    · have hneg := negative_strict hL.le (by linarith) (mul_pos h hL)
      rw [show -(l * (1-b)) = l * (b-1) by ring] at hneg
      exact (hneg.ne hz).elim
  subst l
  have h0 : 2 * (1-b) * ((1-b)-2) ^ 2 = 0 := by
    rw [← cost_untilted, he]
    ring
  have hlen := sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
  simp only [mass, weight, zero_mul, exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  exact sub_eq_zero.mp hlen

end GaussianOrthoplex.Uniform
