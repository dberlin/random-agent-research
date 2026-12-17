module

public import SharedSummaries.WalshGrid
public import SharedSummaries.Interpolation

/-! From the dyadic transfer bound to weighted Walsh discrepancy for divisibility. -/
@[expose] public section
namespace SharedSummaries
noncomputable section

theorem beta_rate (b : ℕ) : (2:ℝ)^(-β*(b:ℝ)) = P^(2*b)/2^b := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [show -β = Real.logb 2 (P^2) - 1 by
    unfold β; rw [Real.logb_pow]; push_cast; ring]
  rw [Real.rpow_sub (by norm_num), Real.rpow_one,
    Real.rpow_logb (by norm_num) (by norm_num) (pow_pos P_pos 2), div_pow, pow_mul]

/-- Lemma 1 for all real weights of absolute value at most one, with an
explicit constant. No independence of the two factors' product bits is used. -/
theorem walsh_discrepancy_le {b : ℕ} (hb : 21 ≤ b) (a : Word (2*b)) (g : ℕ → ℝ)
    (hg : ∀ p ∈ primes b, |g p| ≤ 1) :
    |discrepancy b (chi a) g| ≤ (32/σ^2)*b*(2:ℝ)^(-β*(b:ℝ))*σ^(zeros a) := by
  refine (discrepancy_le _ _ hg).trans ?_
  refine (div_le_div_of_nonneg_right ((grid_interpolation hb _).trans
    (mul_le_mul_of_nonneg_left (Transfer.grid_bound a) (by positivity))) (by positivity)).trans_eq ?_
  rw [beta_rate, show (2:ℝ)^b = 2^(b-1)*2 by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

theorem walsh_discrepancy : WalshBound := by
  have := sigma_pos
  exact ⟨32/σ^2, by positivity, fun _ hb => walsh_discrepancy_le hb⟩

#print axioms walsh_discrepancy
end
end SharedSummaries
