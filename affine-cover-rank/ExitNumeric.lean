import Ratio

namespace AffineCoverRank.Flats

open Real Finset
noncomputable section

theorem cover_strict {k M γ b : ℝ} (hb : 1 ≤ b) (hm : 1 ≤ M) (hg : 0 < γ)
    (h1 : γ ≤ 1)
    (hk : logb 2 k ≤ 1 + logb 2 M + 2*b*(24*logb 2 (3*M) + 48*b + 1)) :
    logb 2 k < 1024*b*(⌈64*(10 + logb 2 (M/γ) + b)/γ⌉₊ : ℝ) := by
  have hm0 : 0 ≤ logb 2 M := logb_nonneg (by norm_num) hm
  have hb0 : 0 ≤ b := by linarith
  have h3 : logb 2 (3*M) ≤ 2 + logb 2 M := by
    refine (logb_le_logb_of_le (by norm_num) (by positivity)
      (show 3*M ≤ (2*2)*M by linarith)).trans ?_
    rw [logb_mul (by norm_num) (by positivity), logb_mul (by norm_num) (by norm_num),
      logb_self_eq_one (by norm_num)]
    norm_num
  have hlog : logb 2 M ≤ logb 2 (M/γ) :=
    logb_le_logb_of_le (by norm_num) (by positivity)
      ((le_div_iff₀ hg).mpr (mul_le_of_le_one_right (by positivity) h1))
  have hc : 10 + logb 2 M + b ≤ (⌈64*(10 + logb 2 (M/γ) + b)/γ⌉₊ : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hg]
    exact (mul_le_of_le_one_right (by positivity) h1).trans (by linarith)
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hc (by positivity))
  linarith [mul_le_mul_of_nonneg_left h3 hb0, le_mul_of_one_le_left hm0 hb, sq_nonneg b]

theorem ratio_parameters {n : ℕ} (Y : Finset (Cube n)) {δ s L : ℝ} (hs : 1 ≤ s)
    (hd : 0 < δ) (h1 : δ ≤ 1) (hl : 8 ≤ L) (floor : δ*2^n ≤ (Y.card:ℝ)) :
    let A := logb 2 (2^n / Y.card)
    let D := 10240*(A+1)/δ^2
    let B := 5*(32*(A+1)/L*2^n)/(2*(δ^2*2^n/(128*s)))
    1 ≤ D ∧ D ≤ 10240*(1+logb 2 (1/δ))/δ^2 ∧ 0 < B ∧ B = D*s/L ∧ 0 ≤ A := by
  intro A D B
  have hy : 0 < (Y.card : ℝ) := lt_of_lt_of_le (by positivity) floor
  have hy' : (Y.card : ℝ) ≤ 2^n := by
    have h : Y.card ≤ 2^n := by
      simpa [Cube, Fintype.card_fun, ZMod.card] using Y.card_le_univ
    exact_mod_cast h
  have ha : 0 ≤ A := logb_nonneg (by norm_num) ((one_le_div hy).mpr hy')
  have ha' : A ≤ logb 2 (1/δ) := by
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    rw [div_le_div_iff₀ hy hd, one_mul, mul_comm]
    exact floor
  have hl0 : 0 < L := by linarith
  have heq : B = D*s/L := by
    unfold B D
    field_simp
    ring
  refine ⟨?_, ?_, ?_, heq, ha⟩
  · unfold D
    rw [one_le_div (by positivity)]
    nlinarith
  · unfold D
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [heq]
    unfold D
    positivity

end
end AffineCoverRank.Flats
