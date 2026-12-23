import Strong

namespace AffineCoverRank.Flats

open Real
noncomputable section

theorem bit_choice {J B : ℝ} {w : ℕ} (hw : 1 ≤ w) (hj : 1 ≤ J) (hb : 0 < B)
    (hj' : logb 2 B ≤ J) :
    ∃ a : ℕ, (B*w)^2 ≤ (2:ℝ)^a ∧ (a:ℝ) ≤ 1 + 2*J + 2*logb 2 w := by
  have hw1 : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hw0 : 0 < (w : ℝ) := zero_lt_one.trans_le hw1
  have hlog : 0 ≤ logb 2 w := logb_nonneg (by norm_num) hw1
  let x := 2 * (J + logb 2 w)
  refine ⟨⌈x⌉₊, ?_, ?_⟩
  · rw [sq, ← rpow_natCast, ← logb_le_iff_le_rpow (by norm_num) (by positivity)]
    apply le_trans _ (Nat.le_ceil x)
    rw [logb_mul (by positivity) (by positivity), logb_mul hb.ne' hw0.ne']
    dsimp [x]
    linarith
  · have hx : 0 ≤ x := by dsimp [x]; linarith
    have h := Nat.ceil_lt_add_one hx
    dsimp [x] at h ⊢
    linarith

theorem count_choice {L : ℝ} {w t : ℕ} (hL : 8 ≤ L) (hw : (w:ℝ) ≤ L)
    (ht : t*w ≤ 2*(⌈2*L⌉₊ + w)) : (t:ℝ) * w ≤ 8*L := by
  have ht' : (t : ℝ) * w ≤ 2 * ((⌈2*L⌉₊ : ℝ) + w) := by exact_mod_cast ht
  linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*L by linarith)]

theorem rank_choice {L : ℝ} {k a t : ℕ} (hL : 8 ≤ L) (hk : 0 < k)
    (hkl : logb 2 (2*(k:ℝ)) ≤ L) (hcost : ((t*a:ℕ):ℝ) ≤ L/32) :
    2^(t*a) * (2*k) ≤ (2:ℕ)^⌈2*L⌉₊ := by
  rw [logb_le_iff_le_rpow (by norm_num) (by positivity)] at hkl
  have h : (2 : ℝ)^(t*a) * (2*k) ≤ (2 : ℝ)^⌈2*L⌉₊ := by
    refine (mul_le_mul_of_nonneg_left hkl (by positivity)).trans ?_
    rw [← rpow_natCast, ← rpow_add (by norm_num), ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    linarith [Nat.le_ceil (2*L)]
  exact_mod_cast h

end
end AffineCoverRank.Flats
