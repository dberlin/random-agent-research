module

public import SharedSummaries.Potential

/-! The mask is read from the low bit, using blocks `1`, `00`, `010`, `011`.
The last two unpaired positions account for a single factor `σ⁻²`. -/
@[expose] public section
namespace SharedSummaries.Transfer
open Finset
noncomputable section

theorem grid_plain {n : ℕ} (a : Word n) : grid a ψ ≤ P^n := by
  induction n with
  | zero =>
    simp [grid, ψ, z, amp_one, trig, chi, value, sign]
  | succ n ih =>
    rw [grid_succ, pow_succ']
    exact (grid_le _ (step_le (a 0))).trans (mul_le_mul_of_nonneg_left (ih _) P_pos.le)

theorem grid_short {n : ℕ} (a : Word n) (hn : n ≤ 2) :
    grid a ψ * σ^2 ≤ P^n * σ^(zeros a) := by
  have h : zeros a ≤ 2 := (card_filter_le _ _).trans (by simpa using hn)
  exact mul_le_mul (grid_plain a) (pow_le_pow_of_le_one sigma_pos.le sigma_lt_one.le h)
    (sq_nonneg _) (pow_nonneg P_pos.le _)

theorem grid_weighted {n : ℕ} (a : Word n) : grid a ψ * σ^2 ≤ P^n * σ^(zeros a) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · exact grid_short a hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
    have hp := P_pos
    have hs := sigma_pos
    rcases bit_cases (a 0) with h0|h0
    · rcases bit_cases (tail a 0) with h1|h1
      · rw [grid_succ, grid_succ, h0, h1]
        calc
          _ ≤ (P^2 * σ^2 * grid (tail (tail a)) ψ) * σ^2 :=
            mul_le_mul_of_nonneg_right (grid_le _ block00) (sq_nonneg _)
          _ = P^2 * σ^2 * (grid (tail (tail a)) ψ * σ^2) := by ring
          _ ≤ P^2 * σ^2 * (P^(m+1) * σ^zeros (tail (tail a))) :=
            mul_le_mul_of_nonneg_left (ih (m+1) (by omega) _) (by positivity)
          _ = _ := by
            rw [zeros_succ a, zeros_succ (tail a), h0, h1, ite_eq_left rfl, pow_add σ,
              pow_add σ, pow_add P (m+1) 2]
            ring
      · rw [grid_succ, grid_succ, grid_succ, h0, h1]
        let v := tail (tail (tail a))
        have hz : zeros a ≤ 2 + zeros v := by
          rw [zeros_succ, zeros_succ, zeros_succ, h0, h1]
          unfold v
          simp only [one_ne_zero, ite_false, ite_true]
          split <;> omega
        calc
          _ ≤ (P^3 * σ^2 * grid v ψ) * σ^2 :=
            mul_le_mul_of_nonneg_right (grid_le _ (block01b _)) (sq_nonneg _)
          _ = P^3 * σ^2 * (grid v ψ * σ^2) := by ring
          _ ≤ P^3 * σ^2 * (P^m * σ^zeros v) :=
            mul_le_mul_of_nonneg_left (ih m (by omega) _) (by positivity)
          _ = P^(m+3) * σ^(2 + zeros v) := by rw [pow_add, pow_add]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one sigma_pos.le sigma_lt_one.le hz) (by positivity)
    · rw [grid_succ, h0]
      calc
        _ ≤ (P * grid (tail a) ψ) * σ^2 :=
          mul_le_mul_of_nonneg_right (grid_le _ step_one) (sq_nonneg _)
        _ = P * (grid (tail a) ψ * σ^2) := by ring
        _ ≤ P * (P^(m+2) * σ^zeros (tail a)) :=
          mul_le_mul_of_nonneg_left (ih (m+2) (by omega) _) P_pos.le
        _ = _ := by
          rw [zeros_succ a, h0, ite_eq_right one_ne_zero, zero_add, pow_succ' P (m+2)]
          ring

theorem grid_bound {n : ℕ} (a : Word n) :
    (∑ k ∈ range (2^n), ‖trig (chi a) ((k:ℝ)/2^n)‖) ≤ P^n * σ^(zeros a) / σ^2 := by
  apply le_trans _ ((le_div_iff₀ (pow_pos sigma_pos 2)).mpr (grid_weighted a))
  exact sum_le_sum fun k _ => le_mul_of_one_le_right (norm_nonneg _) (psi_bounds _).1

end
end SharedSummaries.Transfer
