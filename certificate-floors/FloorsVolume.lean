import Mathlib.Data.Nat.Choose.Sum

namespace Floors.Matching
open Finset

theorem volume {j : ℕ} (hj : 3 ≤ j) :
    (∑ i ∈ range (j + 1), (100 * j).choose i) ≤ 2 ^ (10 * j) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 99) (n := 99 * j))
  calc
    _ = ∑ i ∈ range (j + 1), 99 ^ (99 * j) * (100 * j).choose i := mul_sum ..
    _ ≤ ∑ i ∈ range (j + 1), 1 ^ i * 99 ^ (100 * j - i) * (100 * j).choose i := by
      refine sum_le_sum fun i hi => ?_
      have := mem_range.mp hi
      rw [one_pow, one_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ ∑ i ∈ range (100 * j + 1), 1 ^ i * 99 ^ (100 * j - i) * (100 * j).choose i :=
      sum_le_sum_of_subset (range_mono (by omega))
    _ = 100 ^ (100 * j) := (add_pow (1 : ℕ) 99 (100 * j)).symm
    _ ≤ 99 ^ (99 * j) * 2 ^ (10 * j) := by
      rw [pow_mul, pow_mul 99, pow_mul 2, ← mul_pow]
      exact Nat.pow_le_pow_left (by decide) j

theorem volume_budget {j : ℕ} (hj : 3 ≤ j) :
    (2 ^ (10 * j) * 2 ^ j + 2) * 2 ^ (10 * j) < 2 ^ (100 * j - (j + 1)) := by
  rw [← pow_add]
  have h : 2 ≤ 2 ^ (10 * j + j) := by
    exact Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 10 * j + j by omega)
  calc
    _ ≤ (2 ^ (10 * j + j) * 2) * 2 ^ (10 * j) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (10 * j + j + 1 + 10 * j) := by rw [← pow_succ, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

end Floors.Matching
