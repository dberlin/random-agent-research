module
public import Mathlib

@[expose] public section

namespace DepthThree

open Finset

private theorem sauer_expansion (K x : ℕ) :
    ∑ S : Finset (Fin K), x ^ (K - S.card) = (1 + x) ^ K := by
  simpa only [Fintype.card_fin, one_pow, one_mul] using
    Fintype.sum_pow_mul_eq_add_pow (Fin K) (1 : ℕ) x

theorem sauer_total (K : ℕ) :
    ∑ S : Finset (Fin K), 15 ^ (K - S.card) = (16 : ℕ) ^ K :=
  sauer_expansion K 15

theorem sauer_tail (K a : ℕ) :
    2 ^ K * (∑ S ∈ (univ : Finset (Finset (Fin K))).filter (fun S => S.card ≤ a),
      15 ^ (K - S.card)) ≤ (2 : ℕ) ^ a * 31 ^ K := by
  have h : ∑ S : Finset (Fin K), 30 ^ (K - S.card) = (31 : ℕ) ^ K :=
    sauer_expansion K 30
  rw [← h, mul_sum, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset (filter_subset (fun S : Finset (Fin K) => S.card ≤ a) _))
  apply sum_le_sum
  intro S hS
  have ha := (mem_filter.mp hS).2
  rw [show (30 : ℕ) = 2 * 15 by decide, mul_pow, ← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- At cutoff `K / 32` the tail loses at least one bit per 96 coordinates. -/
theorem sauer_tail_geometric (K : ℕ) :
    2 ^ (K / 96) * (∑ S ∈ (univ : Finset (Finset (Fin K))).filter (fun S => S.card ≤ K / 32),
      15 ^ (K - S.card)) ≤ (16 : ℕ) ^ K := by
  have block : (2 : ℕ) ^ 4 * 31 ^ 96 < 32 ^ 96 := by norm_num
  have h : (2 : ℕ) ^ (K / 96 + K / 32) * 31 ^ K ≤ 32 ^ K := by
    by_contra! hlt
    apply (Nat.pow_lt_pow_left hlt (show (96 : ℕ) ≠ 0 by decide)).not_ge
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm K 96]
    rw [pow_mul 32 96 K]
    refine le_trans ?_ (Nat.pow_le_pow_left block.le K)
    rw [mul_pow, ← pow_mul, ← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) ^ K by positivity)
  rw [mul_left_comm, ← mul_pow]
  refine (Nat.mul_le_mul_left _ (sauer_tail K (K / 32))).trans ?_
  rw [← mul_assoc, ← pow_add]
  exact h

#print axioms sauer_total
#print axioms sauer_tail
#print axioms sauer_tail_geometric

end DepthThree
