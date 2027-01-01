module

public import UniformJetBounds

@[expose] public section
open Real
namespace GaussianOrthoplex.Uniform

noncomputable def polynomial (L z : ℝ) : ℝ :=
  ((6 * L ^ 2 - 18 * L + 8) * z ^ 2 + (-12 * L ^ 2 + 16 * L) * z + 12 * L ^ 2) * exp z +
    L * z * (exp z) ^ 2 - 12 * L ^ 2 - 17 * L * z - 8 * z ^ 2

theorem polynomial_positive {L z : ℝ} (hL : 0 ≤ L) (hz : 0 < z) :
    0 ≤ polynomial L z ∧ (polynomial L z = 0 → L ≤ 2) := by
  have hj := jet_positive L hL z hz.le
  rw [two_mul z, exp_add] at hj
  have he : 2 * z ^ 3 * (L - 2 + (3 * L - 4) * z / 8) ^ 2 ≤ polynomial L z := by
    unfold polynomial
    linarith only [hj]
  refine ⟨le_trans (by positivity) he, fun h => ?_⟩
  by_contra! hl
  have hp : 0 < L - 2 + (3 * L - 4) * z / 8 :=
    add_pos (sub_pos.mpr hl) (div_pos (mul_pos (by linarith) hz) (by norm_num))
  exact (lt_of_lt_of_le (by positivity) he).ne' h

private theorem polynomial_flip (L x : ℝ) :
    polynomial L (-x) = -exp (-x) * ((8 * x ^ 2 - 17 * L * x + 12 * L ^ 2) * exp x +
      L * x * exp (-x) - 12 * L ^ 2 + (-12 * L ^ 2 + 16 * L) * x +
        (-6 * L ^ 2 + 18 * L - 8) * x ^ 2) := by
  have he : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  unfold polynomial
  linear_combination (8 * x ^ 2 - 17 * L * x + 12 * L ^ 2) * he

theorem polynomial_negative {L x : ℝ} (hL : 0 ≤ L) (hu : L ≤ 5 / 2) (hx : 0 < x) :
    polynomial L (-x) ≤ 0 ∧ (polynomial L (-x) = 0 → L ≤ 2) := by
  have hj := jet_negative L hL hu x hx.le
  rw [neg_one_mul] at hj
  let B := (8 * x ^ 2 - 17 * L * x + 12 * L ^ 2) * exp x + L * x * exp (-x) -
    12 * L ^ 2 + (-12 * L ^ 2 + 16 * L) * x + (-6 * L ^ 2 + 18 * L - 8) * x ^ 2
  have he : (L - 2) ^ 2 * x ^ 4 / 2 ≤ B := by
    unfold B
    linarith only [hj, mul_nonneg (sq_nonneg (L - 2 - x / 4)) (pow_pos hx 3).le]
  rw [polynomial_flip]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le)
    (le_trans (by positivity) he), fun h => ?_⟩
  by_contra! hl
  have hb : 0 < B := lt_of_lt_of_le
    (div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hl)) (pow_pos hx 4)) (by norm_num)) he
  exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr (exp_pos (-x))) hb).ne h

end GaussianOrthoplex.Uniform
