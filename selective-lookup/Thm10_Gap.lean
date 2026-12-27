module

public import Thm10_Counting

/-! A parameter family where the logarithmic slack is necessary. The true
feedback cost grows, while its counting estimate stays bounded. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Real
noncomputable section

private theorem compare_choose {m d B : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (hd : ∀ i < B, ((m - i : ℕ) : ℝ) ≤ r * ((d - i : ℕ) : ℝ)) (j : ℕ) (hj : j ≤ B) :
    (m.choose j : ℝ) ≤ r ^ B * d.choose j := by
  suffices (m.choose j : ℝ) ≤ r ^ j * d.choose j by
    exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hj) (by positivity))
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := mul_le_mul (ih (by omega)) (hd j hj) (by positivity) (by positivity)
    have hw (x : ℕ) : (x.choose (j + 1) : ℝ) * (j + 1 : ℕ) = x.choose j * ((x - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq x j
    apply le_of_mul_le_mul_right _ (show 0 < ((j + 1 : ℕ) : ℝ) by positivity)
    rw [hw, mul_assoc, hw, pow_succ]
    exact h1.trans_eq (by ring)

private theorem compare_parity {m d B : ℕ} {C : ℝ}
    (h : ∀ j ≤ B, (m.choose j : ℝ) ≤ C * d.choose j) :
    (parityCount m B : ℝ) ≤ C * parityCount d B := by
  suffices ∀ j ≤ B, (parityCount m j : ℝ) ≤ C * parityCount d j from this B le_rfl
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro hj; simpa [parityCount] using h 0 hj
  | one => intro hj; simpa [parityCount] using h 1 hj
  | more j ih _ =>
    intro hj
    simp only [parityCount, Nat.cast_add, mul_add]
    exact add_le_add (ih (by omega)) (h _ hj)

/-- The upper bound holds for arbitrary deletion counts, not just floor log B. -/
theorem count_deletion {m B h : ℕ} (hm : 0 < m) (hb : 2 * (B + h) ≤ m) :
    logb 2 (countRatio m (m - h) B) ≤ 2 * (B : ℝ) * h / m / log 2 := by
  have hm' : 0 < (m : ℝ) := by positivity
  let r := 1 + 2 * (h : ℝ) / m
  have hr : 1 ≤ r := by unfold r; simp only [le_add_iff_nonneg_right]; positivity
  have hd (i : ℕ) (hi : i < B) : ((m - i : ℕ) : ℝ) ≤ r * ((m - h - i : ℕ) : ℝ) := by
    have he : (m : ℝ) ≤ 2 * ((m - h - i : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ 2 * (m - h - i) by omega)
    have hs : ((m - i : ℕ) : ℝ) = ((m - h - i : ℕ) : ℝ) + h := by
      exact_mod_cast (show m - i = m - h - i + h by omega)
    unfold r
    rw [hs, add_mul, one_mul, add_le_add_iff_left, div_mul_eq_mul_div, le_div_iff₀ hm']
    nlinarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) h)]
  have hp := parity_pos (show 0 < m - h by omega) B
  have hpm := parity_pos hm B
  have hc : countRatio m (m - h) B ≤ r ^ B := by
    rw [countRatio, div_le_iff₀ (by positivity)]
    exact compare_parity (compare_choose hr hd)
  have hl := Real.log_le_log (by unfold countRatio; positivity) hc
  rw [Real.log_pow] at hl
  rw [Real.logb]
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  have hlr : log r ≤ 2 * (h : ℝ) / m := by
    simpa [r] using Real.log_le_sub_one_of_pos (by linarith : 0 < r)
  exact hl.trans ((mul_le_mul_of_nonneg_left hlr (Nat.cast_nonneg B)).trans_eq (by ring))

/-- For the upper side of the paper's scaling, take `q=M−1−⌊log₂ B⌋`.
The exact number of forward bits is `1+⌊log₂ B⌋`; its counting logarithm
is bounded by a constant independent of b and B. -/
theorem necessary_gap (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    {b : ℕ} (hb : 0 < b) (hM : Fintype.card ι = 2 ^ b) (hB : 4 * Fintype.card I ≤ Fintype.card ι)
    {C : ℝ} (hscale : (Fintype.card I : ℝ) ≤ C * 2 ^ b / b) :
    let B := Fintype.card I
    let M := Fintype.card ι
    let h := Nat.log 2 B
    let q := M - 1 - h
    1 ≤ q ∧ exactForward (oddVec : (I → ι) → Vec ι) q = 1 + h ∧
      logb 2 (countRatio M (q + 1) B) ≤ 2 * C / log 2 := by
  have hi := Fintype.card_pos (α := I)
  have h0 := Nat.log_le_self 2 (Fintype.card I)
  have hlog : Nat.log 2 (Fintype.card I) ≤ b := by
    exact (Nat.log_mono_right (b := 2) (by omega : Fintype.card I ≤ 2 ^ b)).trans_eq
      (Nat.log_pow (by decide : 1 < 2) b)
  dsimp only
  refine ⟨by omega, exactForward_log_gap ι I (by omega), ?_⟩
  rw [show Fintype.card ι - 1 - Nat.log 2 (Fintype.card I) + 1 =
    Fintype.card ι - Nat.log 2 (Fintype.card I) by omega]
  apply (count_deletion (by omega) (by omega)).trans
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  rw [hM, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hscale
  have hh : (Nat.log 2 (Fintype.card I) : ℝ) ≤ b := by exact_mod_cast hlog
  nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]

end
end SelectiveLookup.Feedback
