module
public import WeightedPort

@[expose] public section
namespace PartialComposition.Weighted.Delay
noncomputable section

open Finset

def window (r j : ℕ) := Finset.Ico (j-r) j

theorem sum_window_succ (f : ℕ → ℝ) {r : ℕ} (j : ℕ) (hr : 0 < r) :
    (∑ k ∈ window r (j+1), f k) = (∑ k ∈ window r j, f k) + f j -
      (if r ≤ j then f (j-r) else 0) := by
  unfold window
  rw [sum_Ico_succ_top (show j+1-r ≤ j by omega)]
  by_cases h : r ≤ j
  · rw [ite_eq_left h, show j+1-r = j-r+1 by omega,
      sum_eq_sum_Ico_succ_bot (show j-r < j by omega) f]
    ring
  · rw [ite_eq_right h, sub_zero, show j+1-r = j-r by omega]

theorem sq_sum_window_le {I : Type*} [Fintype I] (w : I → ℕ)
    (f E : I → ℕ → ℝ) (c : I → ℝ) (j : ℕ)
    (hE : ∀ i k, 0 ≤ E i k) (hc : ∀ i, 0 ≤ c i)
    (hf : ∀ i k, f i k ^ 2 ≤ c i * E i k) :
    (∑ i, ∑ k ∈ window (w i) j, f i k) ^ 2 ≤
      (∑ i, (w i : ℝ) * c i) * (∑ i, ∑ k ∈ window (w i) j, E i k) := by
  have hsum (i : I) : 0 ≤ ∑ k ∈ window (w i) j, E i k :=
    sum_nonneg fun k _ => hE i k
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hc i)) (fun i _ => hsum i) ?_
  intro i _
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (window (w i) j)
    (f := fun _ => c i) (g := E i) (fun _ _ => hc i) (fun k _ => hE i k)
    (fun k _ => hf i k)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hsum i)
  apply mul_le_mul_of_nonneg_right _ (hc i)
  rw [window, Nat.card_Ico]
  exact Nat.cast_le.mpr (by omega)

#check window
#check sum_window_succ
#check sq_sum_window_le
#print axioms sum_window_succ
#print axioms sq_sum_window_le

end
end PartialComposition.Weighted.Delay
