import TreeModel

/-! Scalar estimates for the noise parameters in Theorem 3. -/
noncomputable section
namespace RestrictionEnvelope.Tree
open Real

private theorem log_cost_ge_one {η : ℝ} (he : 0 < η) (he' : η ≤ 1) :
    1 ≤ logTwo (3 * exp 1 / η) := by
  have h : 2 ≤ 3 * exp 1 / η := by
    rw [le_div_iff₀ he]
    linarith only [he',add_one_le_exp (1:ℝ)]
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr (by
    rw [one_mul]; exact log_le_log (by norm_num) h)

variable {R : ℕ} {η A γ : ℝ} (he : 0 < η) (he' : η ≤ 1)
  (hA : A = 8*((R:ℝ)+1)*logTwo (3*exp 1/η)) (hg : γ = exp (-A*log 2))

include he he' hA hg in
theorem parameters : 0 < A ∧ 0 < γ ∧ γ < 1 ∧ γ*η ≤ 1/2 := by
  have hl := log_cost_ge_one he he'
  have ha : 1 ≤ A := by
    rw [hA]
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) R]) hl
  have hp : 0 < γ := hg.symm ▸ exp_pos _
  have half : γ ≤ 1/2 := by
    rw [hg, ← exp_log (by norm_num : (0:ℝ) < 1/2),exp_le_exp,log_div (by norm_num) (by norm_num),
      log_one]
    linarith only [mul_le_mul_of_nonneg_right ha (log_pos (by norm_num : (1:ℝ) < 2)).le]
  exact ⟨lt_of_lt_of_le zero_lt_one ha,hp,half.trans_lt (by norm_num),
    (mul_le_of_le_one_right hp.le he').trans half⟩

private theorem binary_floor {A γ : ℝ} (hg : γ = exp (-A*log 2))
    (hp : 0 < γ) (hu : γ < 1) : γ * A ≤ binary γ := by
  have code : logTwo γ = -A := by
    unfold logTwo
    rw [hg,log_exp,mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have h : logTwo (1-γ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (log_nonpos (sub_nonneg.mpr hu.le) (sub_le_self _ hp.le))
      (log_pos (by norm_num : (1:ℝ) < 2)).le
  unfold binary
  rw [code]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu.le) h]

/-- The extra unit pays the reverse-channel remainder when `2 η n ≤ v`. -/
private theorem log_cost {A γ η : ℝ} (he : 0 < η) (hp : 0 < γ) (hg : γ = exp (-A*log 2)) :
    logTwo 3 - logTwo (γ*η) + 1 ≤ A + logTwo (3*exp 1/η) := by
  have h : log γ = -A*log 2 := by rw [hg, log_exp]
  unfold logTwo
  rw [log_mul hp.ne' he.ne', h, log_div (by positivity) he.ne',
    log_mul (by norm_num) (exp_pos _).ne', log_exp]
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

include he he' hA hg in
/-- Charge only the actual number `k` of pieces. The comparison with `R+1`
uses the nonnegative upper bound, not the sign of the original cost. -/
theorem noise_gain {v n k : ℝ} (hn : 0 ≤ n) (hv : 2*η*n ≤ v)
    (hk : 0 ≤ k) (hk' : k ≤ (R:ℝ)+1) :
    A*γ*η*n ≤ v * binary γ - k * (γ*v*logTwo 3 +
      (v*γ*(-logTwo (γ*η)) + 2*γ*η*n - v*binary γ)) := by
  obtain ⟨ha,hp,hu,_⟩ := parameters he he' hA hg
  have v0 : 0 ≤ v := le_trans (by positivity) hv
  have base := mul_le_mul_of_nonneg_left (binary_floor hg hp hu) v0
  let t := logTwo (3*exp 1/η)
  have ht : 0 ≤ t := zero_le_one.trans (log_cost_ge_one he he')
  have cost : γ*v*logTwo 3 + (v*γ*(-logTwo (γ*η)) + 2*γ*η*n - v*binary γ) ≤ γ*v*t := by
    unfold t
    linarith only [base,mul_le_mul_of_nonneg_left hv hp.le,
      mul_le_mul_of_nonneg_left (log_cost he hp hg) (mul_nonneg hp.le v0)]
  have charge := (mul_le_mul_of_nonneg_left cost hk).trans
    (mul_le_mul_of_nonneg_right hk' (mul_nonneg (mul_nonneg hp.le v0) ht))
  have cap : ((R:ℝ)+1)*(γ*v*t) = A*γ*v/8 := by rw [hA]; unfold t; ring
  rw [cap] at charge
  linarith only [base,charge,mul_le_mul_of_nonneg_left hv (mul_nonneg ha.le hp.le),
    mul_nonneg (mul_nonneg ha.le hp.le) v0]

/-- The reverse-channel allowance covers the binary entropy even without
a lower bound on the number of eligible positions. -/
theorem reverse_slack {v n γ η : ℝ} (hv : 0 ≤ v) (hn : 0 ≤ n)
    (hg : 0 < γ) (hg' : γ < 1) (he : 0 < η) (he' : η ≤ 1/16) :
    0 ≤ v*γ*(-logTwo (γ*η)) + 2*γ*η*n - v*binary γ := by
  have small : log η ≤ -1 := by
    have h := log_le_log he he'
    rw [log_div (by norm_num) (by norm_num),log_one,show (16:ℝ) = 2^4 by norm_num,log_pow] at h
    push_cast at h
    have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at b
    linarith only [h,b]
  have pos := sub_pos.mpr hg'
  have rem := log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [log_inv] at rem
  have bound := mul_le_mul_of_nonneg_left rem pos.le
  rw [mul_sub,mul_inv_cancel₀ pos.ne'] at bound
  have cost : binary γ ≤ γ * (-logTwo (γ*η)) := by
    unfold binary logTwo
    rw [log_mul hg.ne' he.ne']
    have hl := log_pos (by norm_num : (1:ℝ) < 2)
    field_simp
    linarith only [bound,mul_le_mul_of_nonneg_left small hg.le]
  rw [sub_nonneg, mul_assoc v γ]
  exact (mul_le_mul_of_nonneg_left cost hv).trans (le_add_of_nonneg_right (by positivity))

#print axioms reverse_slack
#print axioms parameters
#print axioms noise_gain
end RestrictionEnvelope.Tree
