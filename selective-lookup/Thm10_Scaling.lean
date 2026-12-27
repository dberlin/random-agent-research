module

public import Thm10_Gap

/-! The counting error in the lookup regime and an infinite family witnessing
that this error cannot be replaced by a bounded additive constant. -/

@[expose] public section
namespace SelectiveLookup.Feedback
open Real
noncomputable section

private theorem square_bound (b : ℕ) : b ^ 2 ≤ 2 * 2 ^ b := by
  induction b with
  | zero => decide
  | succ b ih =>
    by_cases h : b < 3
    · interval_cases b <;> decide
    · rw [pow_succ (2 : ℕ) b]
      nlinarith

/-- The lower scaling constant suffices. No constant depends on q. -/
theorem counting_scaled (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    {b q : ℕ} (hb : 0 < b) (hM : Fintype.card ι = 2 ^ b)
    (hq : 1 ≤ q) (hqM : q < Fintype.card ι) (hB : 2 * Fintype.card I ≤ Fintype.card ι)
    {c : ℝ} (hc : 0 < c) (hscale : c * 2 ^ b / b ≤ (Fintype.card I : ℝ)) :
    let M := Fintype.card ι
    let B := Fintype.card I
    let L := logb 2 (countRatio M (q + 1) B)
    let R := (exactForward (oddVec : (I → ι) → Vec ι) q : ℝ) - 1
    L ≤ R ∧ R ≤ L + 1 + logb 2 (2 + 2 / c) + 4 * logb 2 (B + 1 : ℝ) := by
  apply counting_log_error ι I hq hqM hB (by positivity : 0 ≤ 2 / c)
  rw [hM, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hlog : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  apply (mul_le_of_le_one_right (Nat.cast_nonneg b) hlog).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  apply le_of_mul_le_mul_right _ (show 0 < (b : ℝ) by positivity)
  rw [div_le_iff₀ (by positivity)] at hscale
  have hs : (b : ℝ) ^ 2 ≤ 2 * 2 ^ b := by exact_mod_cast square_bound b
  nlinarith [mul_le_mul_of_nonneg_left hs hc.le]

/-- At every sufficiently large width in the upper scaling regime, the
logarithmic discrepancy occurs at a legal feedback budget. -/
theorem gap_scaled (ι I : Type) [Fintype ι] [DecidableEq ι] [Fintype I] [Nonempty I]
    {b : ℕ} (hb : 0 < b) (hM : Fintype.card ι = 2 ^ b)
    {C : ℝ} (hwidth : 4 * C ≤ b) (hs : (Fintype.card I : ℝ) ≤ C * 2 ^ b / b) :
    let M := Fintype.card ι
    let B := Fintype.card I
    let q := M - 1 - Nat.log 2 B
    1 ≤ q ∧ q < M ∧ exactForward (oddVec : (I → ι) → Vec ι) q = 1 + Nat.log 2 B ∧
      logb 2 (countRatio M (q + 1) B) ≤ 2 * C / log 2 := by
  have hB : 4 * Fintype.card I ≤ Fintype.card ι := by
    rw [hM]
    have hp : 0 < (b : ℝ) := by positivity
    have h : 4 * (Fintype.card I : ℝ) ≤ 2 ^ b := by
      apply le_of_mul_le_mul_right _ hp
      have h1 := (le_div_iff₀ hp).mp hs
      nlinarith [mul_le_mul_of_nonneg_right hwidth (show (0 : ℝ) ≤ 2 ^ b by positivity)]
    exact_mod_cast h
  obtain ⟨h₁,h₂⟩ := necessary_gap ι I hb hM hB hs
  dsimp only
  exact ⟨h₁,by omega,h₂⟩

private theorem large_width (r : ℕ) : 2 * (r + 2) ≤ 2 ^ (r + 2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r + 1 + 2 = r + 2 + 1 by omega, pow_succ]
    omega

/-- Arbitrarily large examples even with exact scaling `B b = 2^b`. In this
family the true cost minus one is exactly `log₂ B`, not merely of that order. -/
theorem unbounded_gap (r : ℕ) :
    ∃ b B q : ℕ, 4 ≤ b ∧ 0 < B ∧ B * b = 2 ^ b ∧ 1 ≤ q ∧ q < 2 ^ b ∧
      r ≤ Nat.log 2 B ∧
      exactForward (oddVec : (Fin B → Fin (2 ^ b)) → Vec (Fin (2 ^ b))) q = 1 + Nat.log 2 B ∧
      logb 2 (countRatio (2 ^ b) (q + 1) B) ≤ 2 / log 2 := by
  let b := 2 ^ (r + 2)
  have hb : 2 * (r + 2) ≤ b := large_width r
  let B := 2 ^ (b - (r + 2))
  have hpos : 0 < B := by unfold B; positivity
  let _ : NeZero B := ⟨hpos.ne'⟩
  have he : B * b = 2 ^ b := by
    change 2 ^ (b - (r + 2)) * 2 ^ (r + 2) = 2 ^ b
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hl : Nat.log 2 B = b - (r + 2) := Nat.log_pow (by decide) _
  have hu : 4 * B ≤ 2 ^ b := by rw [← he, mul_comm]; exact Nat.mul_le_mul_left B (by omega)
  have hs : (Fintype.card (Fin B) : ℝ) ≤ 1 * 2 ^ b / b := by
    rw [Fintype.card_fin, le_div_iff₀ (by exact_mod_cast (by omega : 0 < b)), one_mul]
    exact_mod_cast he.le
  have hg := necessary_gap (Fin (2 ^ b)) (Fin B) (b := b) (by omega) (Fintype.card_fin _)
    (by simpa only [Fintype.card_fin] using hu) hs
  simp only [Fintype.card_fin, mul_one] at hg
  exact ⟨b, B, 2 ^ b - 1 - Nat.log 2 B, by omega, hpos, he, hg.1,
    by omega, by omega, hg.2⟩

end
end SelectiveLookup.Feedback
