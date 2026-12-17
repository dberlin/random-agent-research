import EntropyData

/-! Numerical separation of the segment, deletion, and entropy scales. -/
noncomputable section
namespace GrowingBudget
open Real Finset
variable {K : ℝ}

theorem deletion_large (hk : 1 ≤ K) : 2^14 ≤ D K := by
  unfold D
  exact Nat.le_mul_of_pos_right _ (Nat.ceil_pos.mpr (by linarith))

theorem depth_four (hk : 1 ≤ K) : 4 ≤ depth K := by
  have h : 1 < (D K : ℝ) := by exact_mod_cast (show 1 < D K by have := deletion_large hk; omega)
  have := Nat.ceil_pos.mpr (div_pos (log_pos h) (show 0 < log 2 by positivity))
  unfold depth
  omega

theorem depth_limit (hk : 1 ≤ K) : depth K ≤ 16 * D K := by
  have hd : 0 < (D K : ℝ) := by exact_mod_cast (show 0 < D K by have := deletion_large hk; omega)
  unfold depth
  refine (Nat.mul_le_mul_left 8 (show ⌈log (D K)/log 2⌉₊ ≤ 2 * D K from ?_)).trans_eq (by ring)
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : 0 < log 2)]
  push_cast
  nlinarith only [log_le_sub_one_of_pos hd, mul_le_mul_of_nonneg_left half_le_log_two hd.le]

theorem cap_limit (hk : 1 ≤ K) : cap K ≤ 2^16 * (D K)^3 := by
  have hd := deletion_large hk
  have h := depth_limit hk
  unfold cap
  calc
    _ ≤ 128 * D K * (17 * D K)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ ≤ _ := by nlinarith only [Nat.zero_le ((D K)^3)]

theorem cap_large (hk : 1 ≤ K) : 2^14 ≤ cap K := by
  have hd := deletion_large hk
  exact hd.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans
    (Nat.le_mul_of_pos_right _ (by positivity)))

theorem segments_large (K : ℝ) : (D K)^8 ≤ segments K := by
  let a := ⌈log (D K) / log 2⌉₊
  have h : D K ≤ 2^a := by
    by_cases h0 : D K = 0
    · simp [h0]
    have hp : 0 < (D K:ℝ) := by positivity
    have e : log (D K) ≤ a * log 2 := (div_le_iff₀ (by positivity : 0 < log 2)).mp (Nat.le_ceil _)
    have u : (D K:ℝ) ≤ 2^a := by rwa [← log_le_log_iff hp (by positivity), log_pow]
    exact_mod_cast u
  exact (Nat.pow_le_pow_left h 8).trans_eq (by rw [← pow_mul, mul_comm a]; rfl)

theorem cap_le_segments (hk : 1 ≤ K) : cap K ≤ segments K := by
  have h : 2^16 ≤ (D K)^5 := by
    exact le_trans (by norm_num : (2:ℕ)^16 ≤ (2^14)^5) (Nat.pow_le_pow_left (deletion_large hk) 5)
  refine (cap_limit hk).trans ((Nat.mul_le_mul_right _ h).trans ?_)
  rw [← pow_add]
  exact segments_large K

theorem mask_budget (K : ℝ) : (segments K + 1)^(D K) ≤ 2^cap K := by
  have h : segments K + 1 ≤ 2^(depth K+1) := by
    unfold segments
    rw [pow_succ]
    have : 0 < 2^depth K := by positivity
    omega
  apply (Nat.pow_le_pow_left h (D K)).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold cap; rw [mul_comm (depth K+1)]
  exact Nat.mul_le_mul (by omega) (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))

theorem red_budget (hk : 1 ≤ K) (M : ℕ) :
    (2:ℝ)^30 * cap K * D K * (8 * unitCost K M) ≤ M := by
  have hd := deletion_large hk
  have hs : 0 < (segments K:ℝ) := by unfold segments; positivity
  have h : 2^30 * cap K * D K * (8 * ⌈K+1⌉₊) ≤ segments K := by
    calc
      _ ≤ 2^30 * (2^16 * D K^3) * D K * (8 * ⌈K+1⌉₊) := by gcongr; exact cap_limit hk
      _ = 2^35 * (D K)^5 := by unfold D; ring
      _ ≤ (D K)^3 * (D K)^5 := Nat.mul_le_mul_right _
        (le_trans (by norm_num : (2:ℕ)^35 ≤ (2^14)^3) (Nat.pow_le_pow_left hd 3))
      _ ≤ _ := by rw [← pow_add]; exact segments_large K
  have h' : (2:ℝ)^30 * cap K * D K * (8 * (⌈K+1⌉₊:ℝ)) ≤ segments K := by exact_mod_cast h
  unfold unitCost
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) M)]

namespace Entropy

def q (K : ℝ) : ℝ := 2^cap K

theorem q_large (hk : 1 ≤ K) : (2:ℝ)^40 * cap K ≤ q K := by
  unfold q
  suffices ∀ n : ℕ, 64 ≤ n → (2:ℝ)^40 * n ≤ 2^n from this _ (by have := cap_large hk; omega)
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (64:ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ _ n]; push_cast; linarith

theorem q_min (hk : 1 ≤ K) : (2:ℝ)^40 ≤ q K := by
  exact (le_mul_of_one_le_right (by norm_num) (show (1:ℝ) ≤ cap K by exact_mod_cast cap_pos hk)).trans
    (q_large hk)

theorem q_pow (K : ℝ) (n : ℕ) : q K ^ n = (2:ℝ)^(n*cap K) := by
  unfold q; rw [← pow_mul, mul_comm]

theorem q_pos (K : ℝ) : 0 < q K := by unfold q; positivity

theorem q_log (K : ℝ) : log (q K) = (cap K:ℝ)*log 2 := log_pow _ _

end Entropy
end GrowingBudget
