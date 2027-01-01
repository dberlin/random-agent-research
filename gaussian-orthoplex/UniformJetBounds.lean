module

public import UniformJet

@[expose] public section
open Real
namespace GaussianOrthoplex.Uniform

theorem jet_positive (L : ℝ) (hL : 0 ≤ L) :
    Jet 2 (6 * L ^ 2 - 18 * L + 8) (-12 * L ^ 2 + 16 * L) (12 * L ^ 2) L 0
      (-12 * L ^ 2) (-17 * L) (-8) (-2 * (L - 2) ^ 2)
      (-(3 * L - 4) * (L - 2) / 2) (-((3 * L - 4) ^ 2) / 32) := by
  refine jet_fifth (by ring) (by ring) (by ring) (by ring) (by ring) ?_
  intro x hx
  have he := add_one_le_exp x
  have h1 : 1 ≤ exp x := by linarith only [he, hx]
  have h2 : 0 ≤ 48 * L ^ 2 - 52 * L + 80 := by
    linarith only [sq_nonneg (24 * L - 13)]
  have h3 : 0 ≤ 72 * L ^ 2 - 200 * L + 160 - 120 * (3 * L - 4) ^ 2 / 32 := by
    linarith only [sq_nonneg (153 * L - 220)]
  have h4 : 0 ≤ 6 * L ^ 2 + 14 * L + 8 := by positivity
  have hs := mul_nonneg (show 0 ≤ 32 * L * x + 80 * L by positivity) (sub_nonneg.mpr he)
  rw [two_mul x, exp_add]
  linarith only [mul_nonneg hs (exp_pos x).le,
    mul_nonneg (mul_nonneg h4 (sq_nonneg x)) (exp_pos x).le,
    mul_nonneg (mul_nonneg h2 hx) (exp_pos x).le, mul_nonneg h3 (exp_pos x).le,
    mul_nonneg (sq_nonneg (3 * L - 4)) (sub_nonneg.mpr h1)]

theorem jet_negative (L : ℝ) (hL : 0 ≤ L) (hu : L ≤ 5 / 2) :
    Jet (-1) 8 (-17 * L) (12 * L ^ 2) L 0 (-12 * L ^ 2) (-12 * L ^ 2 + 16 * L)
      (-6 * L ^ 2 + 18 * L - 8) (-2 * (L - 2) ^ 2) (-(L - 4) * (L - 2) / 2) (-1 / 8) := by
  refine jet_fifth (by ring) (by ring) (by ring) (by ring) (by ring) ?_
  intro x hx
  have he : 1 ≤ exp x := by linarith only [add_one_le_exp x, hx]
  have h1 : exp (-x) ≤ exp x := exp_le_exp.mpr (by linarith)
  have h2 : 0 ≤ 12 * L ^ 2 - 85 * L + 145 := by
    linarith only [sq_nonneg (L - 5 / 2), hu]
  have h3 : 0 ≤ 80 - 18 * L := by linarith only [hu]
  rw [neg_one_mul]
  linarith only [he, mul_nonneg h2 (exp_pos x).le, mul_nonneg (sq_nonneg x) (exp_pos x).le,
    mul_nonneg (mul_nonneg h3 hx) (exp_pos x).le, mul_nonneg hL (exp_pos (-x)).le,
    mul_nonneg (mul_nonneg hL hx) (sub_nonneg.mpr h1)]

end GaussianOrthoplex.Uniform
