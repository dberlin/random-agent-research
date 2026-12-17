module

public import SharedSummaries.Grid

/-! A positive transfer potential, with a strict loss for each block starting in zero. -/
@[expose] public section
namespace SharedSummaries.Transfer
noncomputable section

def z (x : ℝ) : ℝ := amp 1 x
def both (x : ℝ) : ℝ := amp 0 (x/2) + amp 1 (x/2)
def ψ (x : ℝ) : ℝ := 1 + D * z x

theorem amp_zero (x : ℝ) : amp 0 x = ‖1 + phase x‖ / 2 := by simp [amp, sign]
theorem amp_one (x : ℝ) : amp 1 x = ‖1 - phase x‖ / 2 := by simp [amp, sign, sub_eq_add_neg]
theorem amp_nonneg (b : Bit) (x : ℝ) : 0 ≤ amp b x := by unfold amp; positivity

theorem z_bounds (x : ℝ) : 0 ≤ z x ∧ z x ≤ 1 := by
  refine ⟨amp_nonneg _ _, ?_⟩
  rw [z, amp_one]
  have h := norm_sub_le (1:ℂ) (phase x)
  rw [norm_phase, norm_one] at h
  linarith

theorem psi_bounds (x : ℝ) : 1 ≤ ψ x ∧ ψ x ≤ 1+D := by
  unfold ψ
  exact ⟨le_add_of_nonneg_right (mul_nonneg D_pos.le (z_bounds x).1),
    add_le_add_right (mul_le_of_le_one_right D_pos.le (z_bounds x).2) _⟩

theorem phase_half (x : ℝ) : phase (x+1/2) = -phase x := by
  have h : phase (1/2) = -1 := by
    unfold phase
    rw [show 2*Real.pi*(1/2) = Real.pi by ring, Complex.exp_pi_mul_I]
  rw [phase_add, h, mul_neg_one]

theorem swaps (x : ℝ) : amp 0 (x+1/2) = amp 1 x ∧ amp 1 (x+1/2) = amp 0 x := by
  simp only [amp_zero, amp_one, phase_half, sub_eq_add_neg, neg_neg, and_self]

theorem amp_squares (x : ℝ) : amp 0 x ^ 2 + amp 1 x ^ 2 = 1 := by
  have h := Complex.sq_norm (phase x)
  rw [norm_phase, Complex.normSq_apply] at h
  rw [amp_zero, amp_one, div_pow, div_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith

theorem amp_product (x : ℝ) : 2 * amp 0 (x/2) * amp 1 (x/2) = z x := by
  have h : (1 + phase (x/2)) * (1 - phase (x/2)) = 1 - phase x := by
    rw [← sq_sub_sq, one_pow, sq, ← phase_add, add_halves]
  rw [amp_zero, amp_one, z, amp_one, ← h, norm_mul]
  ring

theorem both_square (x : ℝ) : both x ^ 2 = 1 + z x := by
  unfold both
  nlinarith only [amp_squares (x/2), amp_product x]

theorem both_lower (x : ℝ) : 1 + 2 * α * z x ≤ both x := by
  have h : 4 * α + 4 * α^2 = 1 := by
    unfold α
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hz : z x ^ 2 ≤ z x := by nlinarith [(z_bounds x).1, (z_bounds x).2]
  have hb : 0 ≤ both x := add_nonneg (amp_nonneg _ _) (amp_nonneg _ _)
  have hs : (1 + 2 * α * z x)^2 ≤ both x ^ 2 := by
    rw [both_square]
    nlinarith only [congrArg (· * z x) h, mul_le_mul_of_nonneg_left hz (sq_nonneg α)]
  nlinarith only [hb, hs]

theorem both_upper (x : ℝ) : both x + D ≤ P * ψ x := by
  have hp := P_pos
  have hd : 2 * P^2 * D = 1 := by unfold D; field_simp
  have h : 2 * P * (both x + D) ≤ 2 * P * (P * ψ x) := by
    unfold ψ
    have hP : P^2 = 1 + 2*P*D := by
      apply mul_left_cancel₀ P_pos.ne'
      nlinarith only [P_cubic, hd]
    nlinarith only [both_square x, sq_nonneg (both x - P), hP, congrArg (· * z x) hd]
  exact le_of_mul_le_mul_left h (by positivity)

theorem step_zero (x : ℝ) : step 0 ψ x ≤ P * ψ x - D * (1-z x) := by
  have h : step 0 ψ x = both x + D * z x := by
    simp only [step, ψ, both, z, (swaps (x/2)).1, (swaps (x/2)).2]
    rw [show amp 1 x = 2 * amp 0 (x/2) * amp 1 (x/2) from (amp_product x).symm]
    ring
  linarith only [h, both_upper x]

theorem step_one (x : ℝ) : step 1 ψ x ≤ P * ψ x := by
  have h : step 1 ψ x = both x + D := by
    simp only [step, ψ, both, z, (swaps (x/2)).2]
    nlinarith only [congrArg (D * ·) (amp_squares (x/2))]
  exact h.trans_le (both_upper x)

theorem step_le (b : Bit) (x : ℝ) : step b ψ x ≤ P * ψ x := by
  rcases bit_cases b with rfl|rfl
  · exact (step_zero x).trans (sub_le_self _ (mul_nonneg D_pos.le (sub_nonneg.mpr (z_bounds x).2)))
  · exact step_one x

theorem step_z_zero (x : ℝ) : step 0 z x = z x := by
  simp only [step, z, (swaps (x/2)).1, (swaps (x/2)).2]
  have h := amp_product x
  unfold z at h
  nlinarith only [h]

theorem step_z_one (x : ℝ) : step 1 z x = 1 := by
  simp only [step, z, (swaps (x/2)).2, ← sq, add_comm (amp 1 (x/2) ^ 2), amp_squares]

theorem step_gap (b : Bit) (x : ℝ) : step b (fun y => 1-z y) x = both x - step b z x := by
  rcases bit_cases b with rfl|rfl <;> simp only [step, both, (swaps (x/2)).1,
    (swaps (x/2)).2] <;> ring

theorem gap_zero (x : ℝ) : 2 * α ≤ step 0 (fun y => 1-z y) x := by
  rw [step_gap, step_z_zero]
  nlinarith only [both_lower x, (z_bounds x).2, alpha_bounds.2]

theorem gap_one (x : ℝ) : 2 * α * z x ≤ step 1 (fun y => 1-z y) x := by
  rw [step_gap, step_z_one]
  linarith only [both_lower x]

theorem step_deficit (b : Bit) {f g : ℝ → ℝ} {a c : ℝ}
    (h : ∀ x, f x ≤ a * ψ x - c * g x) (x : ℝ) :
    step b f x ≤ a * step b ψ x - c * step b g x := by
  unfold step
  linarith only [mul_le_mul_of_nonneg_left (h (x/2)) (amp_nonneg b (x/2)),
    mul_le_mul_of_nonneg_left (h (x/2+1/2)) (amp_nonneg b (x/2+1/2))]

private theorem deficit (x : ℝ) : P^3 * ψ x * (1-σ^2) ≤ 2 * D * α := by
  have hd := D_pos
  have hp := P_pos
  have hσ : 0 ≤ 1-σ^2 := by nlinarith [sigma_pos, sigma_lt_one]
  calc
    _ ≤ P^3 * (1+D) * (1-σ^2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (psi_bounds x).2 (by positivity)) hσ
    _ = _ := by rw [sigma_sq]; field_simp; ring

theorem block00 (x : ℝ) : step 0 (step 0 ψ) x ≤ P^2 * σ^2 * ψ x := by
  have h : step 0 (step 0 ψ) x ≤ P^2 * ψ x - 2 * D * α := by
    linarith only [step_deficit 0 (g := fun y => 1-z y) step_zero x,
      mul_le_mul_of_nonneg_left (step_le 0 x) P_pos.le,
      mul_le_mul_of_nonneg_left (gap_zero x) D_pos.le]
  have hP : P^2 ≤ P^3 := pow_le_pow_right₀ (by linarith [P_bounds.1]) (by decide)
  have hσ : 0 ≤ 1-σ^2 := by nlinarith [sigma_pos, sigma_lt_one]
  have hψ : 0 ≤ ψ x := by linarith [(psi_bounds x).1]
  linarith only [h, deficit x, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hP hψ) hσ]

theorem block01 (x : ℝ) : step 1 (step 0 ψ) x ≤ P^2 * ψ x - (2*D*α) * z x := by
  linarith only [step_deficit 1 (g := fun y => 1-z y) step_zero x,
    mul_le_mul_of_nonneg_left (step_one x) P_pos.le,
    mul_le_mul_of_nonneg_left (gap_one x) D_pos.le]

theorem block01b (b : Bit) (x : ℝ) : step b (step 1 (step 0 ψ)) x ≤ P^3 * σ^2 * ψ x := by
  have h := step_deficit b block01 x
  have hP : 2*α ≤ P^2 := by nlinarith [P_bounds.1, alpha_bounds.2]
  rcases bit_cases b with rfl|rfl
  · rw [step_z_zero] at h
    linarith only [h, deficit x, mul_le_mul_of_nonneg_left (step_zero x) (sq_nonneg P),
      mul_le_mul_of_nonneg_right hP (mul_nonneg D_pos.le (sub_nonneg.mpr (z_bounds x).2))]
  · rw [step_z_one] at h
    linarith only [h, deficit x, mul_le_mul_of_nonneg_left (step_one x) (sq_nonneg P)]

end
end SharedSummaries.Transfer
