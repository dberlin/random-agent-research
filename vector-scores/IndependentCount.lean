module

public import AnfRank

@[expose] public section

namespace VectorScores

open Finset
open scoped Classical

variable {I B : Type*} [Fintype I] [Fintype B] (v : I → B → ZMod 2)

/-- Each independent family has at most `card B` members, all with nonzero weight.
Equal weights at different indices are still counted separately. -/
theorem independentCost_le_choose :
    independentCost v ≤ ∑ j ∈ range (Fintype.card B + 1),
      2 ^ j * Nat.choose (univ.filter (fun i => v i ≠ 0)).card j := by
  let A := (univ : Finset I).powerset.filter fun T : Finset I =>
    LinearIndependent (ZMod 2) (fun i : T => v i)
  let U := univ.filter (fun i => v i ≠ 0)
  have dim : ∀ T ∈ A, T.card ∈ range (Fintype.card B + 1) := by
    intro T hT
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    simpa only [Fintype.card_coe, Module.finrank_pi] using
      (mem_filter.mp hT).2.fintype_card_le_finrank
  change (∑ T ∈ A, 2 ^ T.card) ≤ _
  rw [← sum_fiberwise_of_maps_to dim]
  refine sum_le_sum fun j _ => ?_
  have sub : A.filter (fun T => T.card = j) ⊆ U.powersetCard j := by
    intro T hT
    obtain ⟨hA, hj⟩ := mem_filter.mp hT
    refine mem_powersetCard.mpr ⟨?_, hj⟩
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).2.ne_zero ⟨i, hi⟩⟩
  refine (sum_le_sum_of_subset sub).trans_eq ?_
  rw [sum_congr rfl (fun T hT => congrArg (fun n => (2 : ℕ) ^ n)
    (mem_powersetCard.mp hT).2), sum_const, card_powersetCard, smul_eq_mul, mul_comm]

theorem sum_two_pow_mul_choose_le (S b : ℕ) :
    (∑ j ∈ range (b + 1), 2 ^ j * Nat.choose S j) ≤ 3 ^ S := by
  have eq : 3 ^ S = ∑ j ∈ range (S + 1), 2 ^ j * Nat.choose S j := by
    simpa using (add_pow (2 : ℕ) 1 S)
  rw [eq]
  rcases le_total b S with h | h
  · exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))
  · apply le_of_eq
    symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt hj, mul_zero]

theorem independentCost_le_three_pow :
    independentCost v ≤ 3 ^ (univ.filter (fun i => v i ≠ 0)).card :=
  (independentCost_le_choose v).trans (sum_two_pow_mul_choose_le _ _)

end VectorScores
