module

public import PromiseAdaptiveSchedule

@[expose] public section
noncomputable section
namespace PartialComposition.Adaptive
open Finset
open scoped Classical

variable {N j : ℕ} {s : Finset ℕ}

lemma allowance_sum (h : ∀ j ∈ s, j ≤ N) : ∑ j ∈ s, allowance N j ≤ 1/256 := by
  have sub : s ⊆ range (N+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (h j hj))
  apply (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by unfold allowance; positivity)).trans
  simp only [allowance,← sum_div]
  rw [div_le_iff₀ (by positivity)]
  have g := geom_sum_mul (2:ℝ) (N+1)
  rw [pow_succ] at g
  rw [pow_add]
  linarith

/-- The allowances grow geometrically with the dyadic price. Their
corresponding precision reserves decrease arithmetically. -/
def reserve (N j : ℕ) : ℝ := (2:ℝ)^j*(10+(N-j:ℕ))

lemma reserve_eq (N : ℕ) : ∑ j ∈ range (N+1), reserve N j = 22*2^N - (12+N) := by
  induction N with
  | zero => norm_num [reserve]
  | succ n ih =>
    rw [sum_range_succ']
    have e (j : ℕ) : reserve (n+1) (j+1) = 2*reserve n j := by
      rw [reserve,reserve,Nat.succ_sub_succ_eq_sub,pow_succ]; ring
    simp_rw [e]
    rw [← mul_sum,ih,reserve]
    simp only [Nat.sub_zero,Nat.cast_add,Nat.cast_one,pow_zero,pow_succ]
    ring

lemma reserve_cost (h : ∀ j ∈ s, j ≤ N) : ∑ j ∈ s, reserve N j ≤ 22*2^N := by
  have sub : s ⊆ range (N+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (h j hj))
  apply (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by unfold reserve; positivity)).trans
  rw [reserve_eq]
  exact sub_le_self _ (by positivity)

end PartialComposition.Adaptive
